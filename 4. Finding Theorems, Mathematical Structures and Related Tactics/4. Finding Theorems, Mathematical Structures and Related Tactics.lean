import Mathlib.Tactic
import Mathlib.Data.Set.Basic
/-# 4. Finding Theorems, Mathematical Structures and Related Tactics-/

/-**4.1 Finding Theorems**-/

/-Formalizing mathematics in Lean is less about memorizing hundreds of
theorem names than about knowing *where to look* and *which automated
tactic applies*. This section collects the search tools, the naming
conventions that make guesses pay off, and the main automation tactics.-/

/-*4.1.1 Where to Search*-/

/-Recall `#check` and `#eval` from Lecture 1. Beyond inspecting a
known name, these resources help you *find* one:
- `#check` / `#print` inspect a name in the editor; `#help tactic t` documents a tactic;
- *Mathlib docs* (mathlib4_docs): official documentation, search by theorem name;
- *LeanSearch* (leansearch.net): semantic search by natural language or formal statement;
- *Loogle* (loogle.lean-lang.org): search by the *type* of a theorem;
- *Zulip chat* (leanprover.zulipchat.com): ask the community.

Two hints usable directly in the editor are `exact?` (suggests a term
closing the goal) and `apply?` (suggests an applicable theorem).-/

#check Nat.add_comm
#help tactic simp

example (a b : Nat) : a + b = b + a := by
  exact?

example (a b : Nat) : a + b = b + a := by
  apply?

example (a b : Nat) : a + b = b + a := by
  exact Nat.add_comm a b

/-*4.1.2 Naming Conventions*-/

/-Mathlib names follow conventions that let you guess a lemma:
- proofs / theorems (`p : Prop`): **snake_case**, often shaped
  `conclusion_of_condition₁_of_condition₂`, e.g. `mem_union_of_mem`;
- types and propositions: **UpperCamelCase**, e.g. `Nat`, `Nonempty`,
  `ExSemigroup`;
- most other terms: **lowerCamelCase**;
- a theorem `A → B → C` is named after its return type `C`.

Common symbol names: `∫` `∈` is `mem`, `∪` `union`, `∩` `inter`, `∅`
`empty`, `+` `add`, `*` `mul`, `≤` `le`, `<` `lt`, `⁻¹` `inv`, `∑`
`sum`. So for `x ∈ s ∪ t → x ∈ s ∨ x ∈ t` you would look for
`Set.mem_union`.-/

variable {α : Type}

example (s t : Set α) (x : α) : x ∈ s ∪ t ↔ x ∈ s ∨ x ∈ t := by
  simp only [Set.mem_union]

example (s t : Set α) (x : α) : x ∈ s → x ∈ s ∪ t := by
  exact Set.mem_union_left t

/-**4.2 Mathematical Structures**-/

/-Most definitions in mathematics follow one pattern: a *carrier* type,
some *operations* on it, and *axioms* those operations satisfy. In
Lecture 3 we saw that `structure` packages exactly this data into a
single type. In this section we first learn to repackage such
structures as *classes* with *instances*, so that Lean fills them in
automatically from the context. We then survey three classical families
of mathematical structures — order, algebraic, and topological — using
the corresponding Mathlib classes, formalize *sets* and *subtypes*, and
finally build a small algebraic hierarchy of our own classes.-/

/-*4.2.1 Motivation: From a `structure` to a `class`*-/

/-Recall `structure` in Lecture 3:
A `structure`(or `record`) is an inductive type with exactly one constructor named *fields*.-/

structure ExAdd (α : Type) where
  add : α → α → α

--If we want to use `add` in `ExAdd`, we must pass an explicit parameter.
def DoubleAdd {α : Type} (s : ExAdd α) (a : α) : α := s.add a a

--But for `class`, we can use it (instance-) implicitly.
class ExAdd' (α : Type) where
  add : α → α → α

#check @ExAdd.add  --(s : ExAdd α)      explicit
#check @ExAdd'.add --[self : ExAdd' α]  instance implicit

def DoubleAdd' {α : Type} [ExAdd' α] (a : α) : α := ExAdd'.add a a

/-Note that, instance implicit parameters are different from the common implicit parameters.
Lean can only infer the values of the common implicit parameters by other explicit parameters.
However, all definitions of the instance-implicit-form are stored in a database.

So every time such an instance implicit parameter is needed,
Lean attempts to synthesize a proper one from that database.
As a result, as long as we have already had one proper definition,
Lean can infer the value automatically.-/

/-*4.2.2 `class`, `instance`, and Instance Implicit Parameters*-/

/-`class` specifies the operations and axioms needed to satisfy this class.
Generally, we should use `instance` to register an implementation in the instance database.-/

class ExSemigroup (α : Type) where
  op : α → α → α
  op_assoc : ∀ a b c : α, op (op a b) c = op a (op b c)

instance : ExSemigroup Nat where
  op := Nat.add
  op_assoc := Nat.add_assoc

def exSquare {α : Type} [ExSemigroup α] (a : α) : α :=
  ExSemigroup.op a a

#eval exSquare 7
#check @exSquare --{α : Type} → [ExSemigroup α] → α → α

infixl:70 " ⋆ " => ExSemigroup.op -- `70`: The bigger the number, the earlier it gets calculated.

theorem exSquare_assoc {α : Type} [ExSemigroup α] (a b c : α) :
    (a ⋆ b) ⋆ c = a ⋆ (b ⋆ c) :=
  ExSemigroup.op_assoc a b c

/-*4.2.3 Sets as Predicates*-/

/-A *predicate* is a function whose return type is `Prop`.
`Set α` is a structure that contains a predicate `Set.Mem : α → Prop`;
So for any `s : Set α`, `s.Mem` is that predicate, meaning `s.Mem : α → Prop`;
The syntactic sugar `x ∈ s` is just `s.Mem x`-/

variable (α : Type) (a : α) (s t : Set α)
#print Set
#print Set.Mem

example (s : Set α) (x : α) : s.Mem x = (x ∈ s) := by rfl
example : (s ⊆ t) = (∀ ⦃x : α⦄, x ∈ s → x ∈ t) := by rfl
example : a ∈ s ∩ t ↔ a ∈ s ∧ a ∈ t := by rfl
example : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := by rfl
example : a ∈ s \ t ↔ a ∈ s ∧ a ∉ t := by rfl
example : a ∈ sᶜ ↔ a ∉ s := by rfl
example : a ∉ s ↔ ¬ a ∈ s := by rfl
example : a ∈ Set.univ ↔ True := by rfl --the predicate of `Set.univ` is defined as `fun _ => True`
example (a : α) : a ∈ (∅ : Set α) ↔ False := by rfl --the predicate of `∅` is defined as `fun _ => False`

/-We can also use the usual propositional tactics (`rcases`, `constructor`, `left`, `intro`)
on set-membership proofs.-/

example (h : a ∈ s ∩ t) : a ∈ s := h.left
example (h₁ : a ∈ s) (h₂ : a ∈ t) : a ∈ s ∩ t := ⟨h₁, h₂⟩
example (r : Set α) (h : a ∈ s ∪ t) (h₁ : s ⊆ r) (h₂ : t ⊆ r) : a ∈ r := by
  rcases h with mem_s | mem_t
  · exact h₁ mem_s
  · exact h₂ mem_t
example : ∀ x : α, x ∈ (Set.univ : Set α) := by intro x; trivial
example : ∀ x : α, x ∉ (∅ : Set α) := by intro x hx; exact hx
#check {x : Nat | ∃ n, 2 * n = x}

/-Recall the `ext` tactic from Lecture 3:
it reduces equality of two objects to equality of their components.
For sets, it reduces `s = t` to membership equivalence for an arbitrary element;
`Set.ext` is the underlying theorem.-/
#check Set.ext
example (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  ext x
  exact h x

--Image `f '' s` and preimage `f ⁻¹' t` are characterized by `Set.mem_image` and `Set.mem_preimage`:

example (β : Type) (f : α → β) (b : β) : b ∈ f '' s ↔ ∃ a ∈ s, f a = b :=
  Set.mem_image f s b
example (β : Type) (f : α → β) (t : Set β) (x : α) : x ∈ f ⁻¹' t ↔ f x ∈ t :=
  Set.mem_preimage

/-*4.2.4 Subtypes and Coercions*-/

/-A *subtype* `{x : α // P x}` is the type of pairs `⟨a, h⟩`,
where `a : α` and `h` is a proof that `P a` holds.
Unlike `∃ x, p x` (which lives in `Prop`), a subtype lives in `Type`,
so we can extract its value via `.val` (or `.1`) and its proof via `.property` (or `.2`).
A set `s` can be coerced to the type `↑s` of its elements;
writing `a : s` triggers this coercion (`CoeSort`), which manufactures the subtype `{x : α // x ∈ s}`.-/

variable (p : α → Prop) (x : s)
#check x.val
#check x.property
#check x.1
#check x.2
#check Subtype.mk

example (s : Set α) (a : s) : α := a.val
example (s : Set α) (a : s) : a.val ∈ s := a.property

/-Subtypes can be nested; just keep track of which `.val` and `.property` belongs to which layer.-/

variable (y : {x : ℝ // x ≥ 0})
variable (z : {x : {x : ℝ // x ≥ 0} // x.val > 0})
#check z.val        --{x : ℝ // x ≥ 0}
#check z.property   --z.val.val > 0
#check z.val.val    --ℝ
#check z.val.property

/-*4.2.5 Order Structures*-/

/-Order structures form a kind of hierarchy:
a data class for the relation,
then law classes adding reflexivity, transitivity, antisymmetry and totality.-/

namespace MyOrder

class LE (α : Type) where
  le : α → α → Prop

infixl:50 " ≼ " => MyOrder.LE.le

class Preorder (α : Type) extends LE α where
  le_refl : ∀ a : α, a ≼ a
  le_trans : ∀ a b c : α, a ≼ b → b ≼ c → a ≼ c

class PartialOrder (α : Type) extends Preorder α where
  le_antisymm : ∀ a b : α, a ≼ b → b ≼ a → a = b

class LinearOrder (α : Type) extends PartialOrder α where
  le_total : ∀ a b : α, a ≼ b ∨ b ≼ a

/-The usual order on `Nat` gives an instance of the hierarchy: -/

instance : LinearOrder Nat where
  le := Nat.le
  le_refl := fun a => Nat.le_refl a
  le_antisymm := fun _ _ => Nat.le_antisymm
  le_trans := fun _ _ _ => Nat.le_trans
  le_total := Nat.le_total

/-Basic facts, valid in every instance of the classes: -/

section basic_theorems

variable {α : Type}

theorem le_antisymm_iff [PartialOrder α] {a b : α} : a ≼ b ∧ b ≼ a ↔ a = b := by
  constructor
  · intro h
    apply PartialOrder.le_antisymm a b
    exact h.1
    exact h.2
  · intro h
    rw [h]
    exact ⟨Preorder.le_refl b, Preorder.le_refl b⟩

theorem le_of_not_le [LinearOrder α] {a b : α} (h : ¬ a ≼ b) : b ≼ a := by
  have h' := LinearOrder.le_total a b
  rcases h' with h1 | h2
  contradiction
  exact h2

end basic_theorems

end MyOrder

/-*4.2.6 Algebraic Structures*-/

/-Following Mathlib's terminology, we introduce the data-carrying classes `One`, `Mul` and `Inv` first,
then build the law classes `Semigroup`, `Monoid` and `Group` on top of them with `extends`.-/

namespace MyAlgebra

class One (α : Type) where
  one : α

class Mul (α : Type) where
  mul : α → α → α

class Inv (α : Type) where
  inv : α → α

/-Notation: `𝟙` and `⋄` are the operations of our classes. We avoid
`1` and `*` so that Mathlib's own notations stay intact.-/

infixl:70 " ⋄ " => MyAlgebra.Mul.mul
notation "𝟙" => MyAlgebra.One.one

/-Contrasting with standard set-theoretic algebra,
a *semigroup* is a TYPE with an associative binary operation;
a *monoid* is a semigroup with a two-sided identity;
a *group* is a monoid with inverses.
`extends`carries the parent fields along and generates the projections below.-/

class Semigroup (α : Type) extends Mul α where
  mul_assoc : ∀ a b c : α, a ⋄ b ⋄ c = a ⋄ (b ⋄ c)

class Monoid (α : Type) extends Semigroup α, One α where
  one_mul : ∀ a : α, 𝟙 ⋄ a = a
  mul_one : ∀ a : α, a ⋄ 𝟙 = a

class Group (α : Type) extends Monoid α, Inv α where
  inv_mul_cancel : ∀ a : α, Inv.inv a ⋄ a = 𝟙

#check Semigroup
#check Monoid
#check Group

--The additive monoid `ℕ` is an instance of our `Monoid` class.

instance : Monoid Nat where
  mul := Nat.add
  one := 0
  mul_assoc := Nat.add_assoc
  one_mul := Nat.zero_add
  mul_one := Nat.add_zero

#eval (2 ⋄ 3 : Nat)  -- 5

/-Basic theorems, proved once at the level of the classes.-/

section basic_theorems

variable {α : Type}

theorem left_inv_eq_right_inv [Monoid α] {a b c : α}
    (hba : b ⋄ a = 𝟙) (hac : a ⋄ c = 𝟙) : b = c := by
  rw [← Monoid.one_mul c, ← hba, Semigroup.mul_assoc, hac, Monoid.mul_one b]

theorem inv_eq_of_mul [Group α] {a b : α} (h : a ⋄ b = 𝟙) : Inv.inv a = b :=
  left_inv_eq_right_inv (Group.inv_mul_cancel a) h

theorem inv_inv [Group α] (a : α) : Inv.inv (Inv.inv a) = a := by
  apply inv_eq_of_mul
  exact Group.inv_mul_cancel a

theorem mul_inv_cancel [Group α] (a : α) : a ⋄ Inv.inv a = 𝟙 := by
  rw [← Group.inv_mul_cancel (Inv.inv a)]
  rw [inv_inv]

end basic_theorems

/-The next layers add a second operation.
A *ring* is an additive group with an associative multiplication distributing over addition;
a *commutative ring* also satisfies `a ⋄ b = b ⋄ a`;
a *domain* has no zero divisors;
a *field* has inverses for all nonzero elements.-/

class Add (α : Type) where
  add : α → α → α

class Zero (α : Type) where
  zero : α

class Neg (α : Type) where
  neg : α → α


infixl:65 " ⊞ " => MyAlgebra.Add.add
notation "𝟘" => MyAlgebra.Zero.zero

class AddSemigroup (α : Type) extends Add α where
  add_assoc : ∀ a b c : α, a ⊞ b ⊞ c = a ⊞ (b ⊞ c)

class AddMonoid (α : Type) extends AddSemigroup α, Zero α where
  zero_add : ∀ a : α, 𝟘 ⊞ a = a
  add_zero : ∀ a : α, a ⊞ 𝟘 = a

class AddGroup (α : Type) extends AddMonoid α, Neg α where
  add_left_neg : ∀ a : α, Neg.neg a ⊞ a = 𝟘

class AddCommGroup (α : Type) extends AddGroup α where
  add_comm : ∀ a b : α, a ⊞ b = b ⊞ a

class Ring (α : Type) extends AddCommGroup α, Monoid α where
  left_distrib : ∀ a b c : α, a ⋄ (b ⊞ c) = a ⋄ b ⊞ a ⋄ c
  right_distrib : ∀ a b c : α, (a ⊞ b) ⋄ c = a ⋄ c ⊞ b ⋄ c
  zero_mul : ∀ a : α, 𝟘 ⋄ a = 𝟘
  mul_zero : ∀ a : α, a ⋄ 𝟘 = 𝟘

class CommRing (α : Type) extends Ring α where
  mul_comm : ∀ a b : α, a ⋄ b = b ⋄ a

class Domain (α : Type) extends CommRing α where
  one_ne_zero : (𝟙 : α) ≠ 𝟘
  mul_eq_zero : ∀ a b : α, a ⋄ b = 𝟘 → a = 𝟘 ∨ b = 𝟘

class Field (α : Type) extends CommRing α, Inv α where
  inv_mul_cancel : ∀ a : α, a ≠ 𝟘 → Inv.inv a ⋄ a = 𝟙
  zero_ne_one : (𝟘 : α) ≠ 𝟙

/-`ℤ` is a domain but not a field; `ℚ` is a field.-/

instance : Domain ℤ where
  add := (· + ·)
  mul := (· * ·)
  one := 1
  zero := 0
  neg := fun a => -a
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := by intros; ring
  right_distrib := by intros; ring
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  mul_comm := Int.mul_comm
  one_ne_zero := by norm_num
  mul_eq_zero := fun a b h => Int.mul_eq_zero.mp h

instance : Field ℚ where
  add := (· + ·)
  mul := (· * ·)
  one := 1
  zero := 0
  neg := fun a => -a
  inv := fun a => a⁻¹
  add_assoc := by intros; ring
  zero_add := by intros; ring
  add_zero := by intros; ring
  add_left_neg := by intros; ring
  add_comm := by intros; ring
  mul_assoc := by intros; ring
  one_mul := by intros; ring
  mul_one := by intros; ring
  left_distrib := by intros; ring
  right_distrib := by intros; ring
  zero_mul := by intros; ring
  mul_zero := by intros; ring
  mul_comm := by intros; ring
  inv_mul_cancel := by
    intro a ha
    field_simp [ha]
  zero_ne_one := by norm_num

#eval (2 ⊞ 3 : ℤ)
#eval (2 ⋄ 3 : ℚ)

/-Some standard examples and their place in the hierarchy:
- `ℤ` is a commutative ring and a domain, but not a field:
  `2` has no inverse in `ℤ`.
- `nℤ` for `n > 1` consists of the multiples of `n`:
  it is closed under `⊞`, negation and `⋄`, but has no multiplicative identity,
  so it is an ideal of `ℤ` rather than a ring in our (unital) sense.
- `pℤ`, for a prime `p`, is a maximal ideal;
  the quotient `ℤ_p = ℤ / pℤ` is a field with `p` elements (Mathlib's `ZMod p`).
- `ℚ` is a field; it is the field of fractions of `ℤ`.-/

/-In Mathlib the corresponding classes are `Ring`, `CommRing`, `IsDomain` and `Field`;
`ℤ`, `ℚ` and `ZMod p` come with instances of them out of the box.-/

/-Due to time constraints, we will not discuss specific theorems here;
there may be supplementary material during the winter holiday.-/

--Algebraic structures and order structures can also be used together.

class OrderedGroup (α : Type) extends Group α, PartialOrder α where
  mul_le_mul : ∀ a b u v : α, a ≤ b → u ⋄ a ⋄ v ≤ u ⋄ b ⋄ v

class LinearOrderedGroup (α : Type) extends OrderedGroup α, LinearOrder α

end MyAlgebra



/-**4.3 Related Tactics**-/

/-Two everyday tools make Lean proofs short: an understanding of
*definitional equality* — the computation that `rfl` relies on — and a
toolbox of *automated tactics* for arithmetic and algebra. We start
with definitional equality and conversion, then survey the tactics.-/

/-*4.3.1 Definitionally Equality: `rfl`, `show` and `change`*-/

/-Recall that we have used `rfl` throughout Lectures 2 and 3 to close
goals like `t = t`, and `rw` (Lecture 2.4) to rewrite by an equality.
Both rely on a single underlying notion, *definitional equality*, which
we now make explicit: two terms are definitionally equal if the kernel
can reduce them to the same normal form without any theorem. This is a
judgment made by computation, not a proposition to prove. The main
reductions are:
- *β reduction*: `(fun x => t) a` reduces to `t[a/x]`;
- *δ reduction*: unfolding a definition `f` to its body;
- *ι reduction*: reducing a `match` / recursor at a constructor.

`rfl` succeeds exactly when the two sides are definitionally equal.-/

example (y : Nat) : (fun x : Nat => x + 1) y = y + 1 := by
  rfl --β reduction

def doubleN (n : Nat) : Nat := n + n

example : doubleN 7 = 14 := by
  rfl --δ reduction

example : (match Nat.succ 3 with | 0 => 0 | Nat.succ k => k) = 3 := by
  rfl --ι reduction

/-`n + 0 = n` holds by `rfl`, but `0 + n = n` does NOT reduce when `n` is a
variable, so it needs a theorem proved by induction.-/

example (n : Nat) : n + 0 = n := by
  rfl --definitionally equal

example (n : Nat) : 0 + n = n := by
  rfl --NOT definitionally equal

example (n : Nat) : 0 + n = n := by
  rw [Nat.zero_add]

/-`rfl` closes `t = t` after reduction automaticly.
However, we can use `show` or `change` to write the reduction explicitly.-/

example (n : Nat) : n + 1 = Nat.succ n := by
  show Nat.succ n = Nat.succ n
  rfl

example (n : Nat) : n + 1 = Nat.succ n := by
  change Nat.succ n = Nat.succ n
  rfl

-- In newer versions of Lean (after 4.22.0), their usage produces subtle differences.
-- We can also use `change T at h` to change the type of hypothesis `h` to `T`.

example (h : 2 + 2 = 4) : True := by
  change 4 = 4 at h
  trivial

/-There is a linter difference between `show` and `change` in .
`show` is whitelisted, while `change` is not whitelisted (Unused tactic).-/

example (a : Nat) : a = a ∧ 2 + 2 = 4 := by
  constructor
  · rfl
  · show 2 + 2 = 4 --`show` is whitelisted.
    rfl

example (a : Nat) : a = a ∧ 2 + 2 = 4 := by
  constructor
  · rfl
  · change 2 + 2 = 4 --`change` is not whitelisted (Unused tactic).
    rfl

/-`show` can also be used to provide a proof term for a goal,
which is useful when the goal is complex or when you want to provide a specific proof strategy.
For example:-/
example : 1 + (2 + 2) = 5 := by
  rw [show 2 + 2 = 4 from rfl]

example : 1 + (2 + 2) = 5 := by
  rw [change 2 + 2 = 4 from rfl]

/-*4.3.2 Conversion Mode: `conv` Navigation*-/

example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  rw [Nat.mul_comm]
  sorry
/-Sometimes `rw` hits the *wrong* occurrence:
`rw [Nat.mul_comm]` in `a * (b * c) = a * (c * b)` rewrites the outermost product first,
not the inner `b * c`.
What's worse, rewriting under a binder, such as a `fun` or `∀`, fails with an ordinary `rw`.

*Conversion mode* solves both by letting us navigate to a specific subterm and act there.
Enter it with `conv`, and inside use navigation commands followed by `rw`, `simp`, `rfl`, etc.-/

example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  conv =>
    lhs -- `lhs` / `rhs` move to the left- / right-hand side of the relation.
    congr
    -- splits the goal into one subgoal per non-dependent, explicit argument of the head function.
    · rfl --the head `a` is already correct
    · rw [Nat.mul_comm] --rewrite only the inner `b * c`

/-`conv in pat =>` jumps straight to the subterm matching `pat`(pattern matching),
saving the manual `lhs`/`congr` walk.
Wildcards such as `_ * c` work too.-/
example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  conv in b * c => rw [Nat.mul_comm]

example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  conv in  _ * c => rw [Nat.mul_comm]

example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  conv =>
    lhs
    arg 2 --enters the `i`-th explicit argument of an application
    rw [Nat.mul_comm]

--We can also use `conv at h` to rewrite a hypothesis.
example (a b c : Nat) (h : a * (b * c) = a * (b * a)) :
  a * (c * b) = a * (b * a) := by
  conv at h in b * c => rw [Nat.mul_comm]
  exact h

/-*4.3.3 The Automated Tactics linked with Algebraic Structures*-/

/- `simp`(already used in Lecture 3) repeatedly rewrites using theorems tagged `@[simp]`
(equalities and iff-lemmas) and unfolds definitions you pass in.
`simp only [...]` restricts the rule set when you need precision;
`simp at h` / `simp at *` also simplifies hypotheses.-/

example (x y z : Nat) : (x + 0) * (0 + y * 1 + z * 0) = x * y := by
  simp

example (x y z : Nat) (p : Nat → Prop) (h : p (x * y)) : p ((x + 0) * (0 + y * 1 + z * 0)) := by
  simp
  exact h

/- `linarith` solves linear arithmetic over ordered rings by contradiction;
`nlinarith` adds nonlinear facts such as squares.
It is a terminal tactic — it either closes the goal or fails.
Give it extra facts as `linarith [h₁, h₂]`.
Note that a product of variables is not linear, so rewrite first if needed.-/

example {a b c d : ℝ} (h1 : a < b) (h2 : b ≤ c) (h3 : c = d) : a + a < d + b := by
  linarith

example {x : ℝ} (h : x ≤ -3) : x ^ 2 ≥ 9 := by
  nlinarith

example {x y : ℝ} (h1 : x = 5) (h2 : 1 ≤ y) : x * y + x ≥ 10 := by
  rw [h1] --removes the nonlinear product x * y
  linarith

/- `norm_num` evaluates numerical expressions (and calls `simp` for nearby simplification);
it does not handle floating-point literals.
`positivity` proves goals `0 ≤ x`, `0 < x`, `x ≠ 0` by breaking expressions down and calling `norm_num`. -/

example : (1 : ℝ) + 1 = 2 := by norm_num
example : ¬ (5 : ℤ) ∣ 12 := by norm_num
example : |(3 : ℝ) - 7| = 4 := by norm_num
example {a : ℤ} (ha : 3 < a) : 0 ≤ a ^ 3 + a := by positivity

/- `ring` / `ring_nf` / `noncomm_ring` normalize polynomial expressions
in (commutative or non-commutative) rings;
`abel` handles additive commutative groups; `group` handles groups.
They often need a preliminary `rw` or `simp` to remove division or uninterpreted functions.-/

example {x y : ℤ} : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by ring
example {R : Type} [Ring R] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 + a * b + b * a := by noncomm_ring
example {G : Type} [AddCommGroup G] (a b : G) :
    2 • (a - b) + a + b = 3 • a - b := by abel

/- `field_simp` clears divisions and inverses, and is typically followed by `ring`.
`omega` decides Presburger arithmetic over `Nat`, which is the first-order theory of the integers
with the operations of addition (+), the order relation (<), and constants 0 and 1.
We may write constant multiples like `3x` in Presburger arithmetic,
however, it doesn't means there is multiplication by variables like `xy`.-/

example (x : ℝ) (h : x > 0) : 1 / x + 1 = (x + 1) / x := by
  field_simp
  ring

example {x : Nat} : x ≥ 1 → x + 1 ≤ 2 * x := by omega
example {x : Nat} : x ≥ 2 → x / 2 ≤ x - 1 := by omega
example : 5 % 2 = 1 := by omega

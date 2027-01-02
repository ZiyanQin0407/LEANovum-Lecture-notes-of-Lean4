import Mathlib.Tactic

/-# 2. Propositions and Logics-/

/-**2.1 Axioms, `sorry` and Consistency**-/
/-An `axiom` adds a new constant to the system without proof.
Once accepted, it may be used freely in later proofs.
If the axioms together are inconsistent, one can prove `False`, and from `False` anything follows.
We will see this rule later.

`sorry` is different. It is not an axiom.
It is a temporary placeholder telling Lean “this proof is unfinished”.
It is useful during development, but a `sorry` does not guarantee correctness.
A finished formal proof should contain NO `sorry`.

Lean’s built-in axioms include function extensionality, propositional extensionality,
and others needed to make the type theory behave as expected.
We should be aware of what assumptions we are adding.-/

-- A hypothetical unsafe demonstration: do not use casually.
axiom Magic : 1 + 1 = 3 --We claim `1 + 1 = 3` is true by assuming a proof `Magic` of `1 + 1 = 3`.

theorem magic_consequence : 1 + 1 = 3 := by
  exact Magic

/-Compare: `sorry` marks an incomplete proof.-/
theorem incomplete : 1 + 1 = 3 := sorry

/-**2.2 Propositions and Tactic Proofs**-/

/-In Lecture 1, we have learned about propositions and their proofs,
which build on the Curry–Howard correspondence.

Recall:
- A proposition `P : Prop` is a type.
- A proof of `P` is a term of type `P`.
- To prove `P` is true is to construct some inhabitant of the type `P`.

Lean’s base logic is constructive, and classical logic is an OPTIONAL extension.
-/

/-*2.2.1 True and False*-/

/-Recall:
`Bool` is an inductive type for computation (living in `Type`), with two constructors: `true`, `false`.
We can `#eval` terms of type `Bool`.

Now we meet `True` and `False`, which live in `Prop`.
Do NOT confuse:
- `true : Bool`        a boolean value for computation
- `True : Prop`        the always-true proposition, with one constructor `True.intro`
- `false : Bool`       a boolean value for computation
- `False : Prop`       the contradictory proposition, with no constructors
-/

#check True
#check False
#check trivial --Same as True.intro

theorem example1 : True := by trivial
theorem example1' : True := True.intro

/-
We have three variants of the "ex falso quodlibet" reasoning.
They are based on the same logical principle, but designed for different situations:
1. False.rec is the raw built-in recursor generated automatically
   for the inductive type False (covered in later lectures).
   It follows the general elimination pattern for inductive types.
2. False.elim is a convenience wrapper built on top of False.rec.
   It directly expresses "from False, derive any conclusion", which matches our logical intuition better.
3. absurd is a combined helper: it takes a statement and its negation, produces False internally,
   then applies explosion to get the final goal. It saves us the step of writing `h2 h1` manually.
-/
#check False.elim
#check False.rec
#check absurd

theorem example2 (P : Prop) (h : False) : P := by contradiction
theorem example2' (P : Prop) (h : False) : P := False.elim h
example (P : Prop) (h : False) : P := False.rec (fun _ => P) h
example (P : Prop) (h1 : P) (h2 : ¬ P) (Q : Prop) : Q := absurd h1 h2

/-*2.2.2 Implication*-/

/-An implication `P → Q` is exactly a function type.
A proof of `P → Q` is a function that takes any proof of `P` and returns a proof of `Q`.

- `intro` : construct an implication, assume the hypothesis.
- `apply` : use an implication, forward reasoning by modus ponens.-/

variable (P Q R : Prop)
#check P → Q

example (q : Q)  : P → Q := by
  intro x
  exact q

example (p : P) (h : P → Q) : Q := by
  apply h
  exact p

example (P Q R : Prop) (p : P) (h : Q → R) (j : P → Q) : R := by
  apply h
  apply j
  exact p

theorem imp_example : P → Q → P := by
  intro hp hq
  exact hp

theorem imp_trans : (P → Q) → (Q → R) → (P → R) := by
  intro hpq hqr hp
  apply hqr
  apply hpq
  exact hp

--The last several steps can also be abbreviated as:
theorem imp_trans' : (P → Q) → (Q → R) → (P → R) := by
  intro hpq hqr hp
  exact hqr (hpq hp)

/-*2.2.3 Conjunction and Disjunction*-/

/-`P ∧ Q` means both `P` and `Q` hold, which is true if and only if both `P` and `Q` are true.-/
#check P ∧ Q
variable (s : P ∧ Q)
#check s.left
#check s.right
#check s.1
#check s.2

variable (t : P ∧ Q ∧ R) --`P ∧ Q ∧ R` means `P ∧ (Q ∧ R)`, not `(P ∧ Q) ∧ R`.
#check t.1
#check t.2
#check t.2.1
#check t.2.2

--If conjuction is in the condition, we can use the tactic `rcases` to deconstruct it.
--If conjuction is in the goal, we can use the tactic `constructor` to deconstruct it.
theorem and_comm' : P ∧ Q → Q ∧ P := by
  intro h
  rcases h with ⟨hp, hq⟩
  constructor
  exact hq
  exact hp

--Or we can use `·` or `{}` to clearly mark each branch.
theorem and_comm'' : P ∧ Q → Q ∧ P := by
  intro h
  rcases h with ⟨hp, hq⟩
  constructor
  · exact hq
  · exact hp

theorem and_comm''' : P ∧ Q → Q ∧ P := by
  intro h
  rcases h with ⟨hp, hq⟩
  constructor
  {exact hq}
  {exact hp}

--The last several steps can also be abbreviated as:
theorem and_comm'''': P ∧ Q → Q ∧ P := by
  intro h
  exact ⟨h.2, h.1⟩

/-`P ∨ Q` means at least one of `P` or `Q` holds,
which is true if and only if `P` is true or `Q` is true.-/
#check P ∨ Q
variable (hp : P) (hq : Q)
#check Or.inr hq
#check Or.inl hp

/-If disjunction is in the condition,
 we can use the tactic `rcases`,`cases` or `cases'` to deconstruct it.-/
example (h : P ∨ Q) : R := by
  rcases h with hp | hq
  /-Where `h` is a disjunction.
  Compared to our usage of `rcases` for conjunction, here we replace `⟨h1,h2⟩` by `h1 | h2`.-/
  · sorry
  · sorry

example (h : P ∨ Q) : R := by
  cases h with
  | inl hp => sorry
  | inr hq => sorry

example (h : P ∨ Q) : R := by
  cases' h with hp hq
  · sorry
  · sorry

--If disjunction is in the goal, we can use the tactic `left` and `right` to deconstruct it.
theorem or_comm' : P ∨ Q → Q ∨ P := by
  intro h
  rcases h with hp | hq
  right
  exact hp
  left
  exact hq

/-*2.2.4 Negation*-/

/-Negation is defined by `¬ P := P → False`.-/
#check ¬P
example : (¬P) = (P → False) := rfl

example (h : P → False) : ¬P := by
  intro p
  apply h
  exact p

example (p : P) (h : ¬P) : False := by
  contradiction

theorem neg_contra : (P → Q) → (¬ Q → ¬ P) := by
  intro hpq hnq hp
  unfold Not at hnq
  apply hnq
  apply hpq
  exact hp


/-*2.2.5 Biconditional*-/

/-`P ↔ Q` is defined as `(P → Q) ∧ (Q → P)`.
-/
variable (h : P ↔ Q)
#check h.mp
#check h.mpr
#check h.1
#check h.2

theorem iff_and_comm : (P ∧ Q) ↔ (Q ∧ P) := by
  constructor
  · exact and_comm' P Q
  · exact and_comm' Q P


/-**2.3 Quantifiers**-/

/-*2.3.1 Universal Quantification*-/

/-`∀ x : α, P x` is a dependent function type (Π-type) defined as `(x : α) → P x`.
A proof takes an arbitrary `x : α` and produces a proof of `P x`.-/
variable (α : Type) (P Q : α → Prop)

example : (∀ x : α, P x) = ((x : α) → P x) := rfl

theorem forall_and' : (∀ x : α, P x) ∧ (∀ x : α, Q x) → (∀ x : α, P x ∧ Q x) := by
  intro h x
  exact ⟨h.1 x, h.2 x⟩

/-*2.3.2 Existential Quantification*-/

/-`∃ x : α, P x` is the inductive predicate `Exists`.
To build it, supply a witness and a proof.
But it is a proposition: we cannot simply extract the witness.-/
namespace Hidden
inductive Exists {α : Sort u} (p : α → Prop) : Prop where
  | intro (w : α) (h : p w) : Exists p
end Hidden

example : (∃ x : α, P x) = (Exists (fun x : α => P x)) := rfl

example : ∃ x : ℕ, x > 0 := by
  exact ⟨1, Nat.zero_lt_succ 0⟩

--Equivalently, we can use `use` to supply the witness and `trivial` to supply the proof.
example : ∃ x : ℕ, x > 0 := by
  use 1
  trivial

theorem exists_and : (∃ x : α, P x ∧ Q x) → (∃ x : α, P x) := by
  intro h
  rcases h with ⟨x, hxP, hxQ⟩
  exact ⟨x, hxP⟩


/-**2.4 Equality**-/

/-Equality `=` is an inductive type.
Its only constructor is `rfl`, which proves `a = a`.
There are two important notions:
- Definitional equality: automatically reduced by Lean, invisible to the user.
- Propositional equality: a statement we must prove.

Tactics for equality:
- `rw [h]` rewrites using an equality `h`.
- `rw [← h]` rewrites in the reverse direction.-/

variable (a b c : ℕ)

theorem eq_trans (h1 : a = b) (h2 : b = c) : a = c := by
  rw [← h2]
  rw [← h1]
theorem eq_trans' (h1 : a = b) (h2 : b = c) : a = c := by
  rw [h1]
  rw [h2]

-- Simply, we can write `rw [h1, h2]` to chain the rewrites.
theorem eq_trans'' (h1 : a = b) (h2 : b = c) : a = c := by
  rw [← h2, ← h1]
theorem eq_trans''' (h1 : a = b) (h2 : b = c) : a = c := by
  rw [h1, h2]

/-**2.5 Intuitionistic Logic and Classical Logic**-/
/-Lean’s core type theory follows intuitionistic logic.
In intuitionistic logic, proofs are constructive:
to prove `P ∨ Q`, we must give either a proof of `P` or a proof of `Q`;
to prove `∃ x, P x`, we must provide an explicit witness `x` together with a proof of `P x`.

Intuitionistic logic does not accept the law of excluded middle (LEM) as a universal principle:
`P ∨ ¬ P` is not automatically true for every proposition `P`.

Classical logic adds LEM. With LEM, we gain non-constructive reasoning.
A canonical example that is not provable in pure intuitionistic logic,
but becomes provable in classical logic, is double negation elimination:
`¬ ¬ P → P`.

Other equivalent classical principles:
- Proof by contradiction: to prove `P`, derive `False` from `¬ P`.
- `¬ (¬ P ∧ ¬ Q) → P ∨ Q` (De Morgan’s law for disjunction, fails constructively).

All intuitionistic theorems remain valid in classical logic.
Classical logic is strictly stronger: it proves statements that have no constructive proof.
-/

variable (P : Prop)
example : P ∨ ¬ P := Classical.em P

example : ¬ ¬ P → P := by
  intro hnnP
  have hlem : P ∨ ¬ P := Classical.em P
  cases hlem with
  | inl hp => exact hp
  | inr hnp => contradiction

--Simply, we can use the tactic `by_contradiction` to prove `¬ ¬ P → P`.
#check by_contradiction

example : ¬ ¬ P → P := by
  intro hnnp
  apply by_contradiction
  exact hnnp

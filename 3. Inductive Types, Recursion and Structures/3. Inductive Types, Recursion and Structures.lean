import Mathlib.Tactic

/-# 3. Inductive Types, Recursion and Structures-/

/-In this lecture we take a closer look at the mechanism behind all of
them: the `inductive` declaration. We then see how to define functions
by recursion and prove facts by induction, and why Lean insists that
every recursive definition terminates. Finally we meet `structure`,
a convenient form of inductive type with named fields.-/

/-**3.1 Inductive Types**-/

/-An `inductive` declaration introduces a new type by listing its
*constructors*. The general shape is

  inductive Foo where
    | constructor₁ : ... → Foo
    | constructor₂ : ... → Foo
    | ...

- Every constructor has the type `... → Foo`.
Constructors are functions which take some arguments
and return an element of the inductive type `Foo` being defined.
Constructors with no arguments are elements of `Foo` by themselves.

- (*closure* property) The type `Foo` is the *smallest* type closed under these constructors,
which contains *only* what the constructors can build.

Here are some simple examples of inductive types in the before lectures.
-/
namespace InductiveExample

inductive Bool where
  | true  : Bool
  | false : Bool

inductive Exists {α : Sort u} (p : α → Prop) : Prop where
  | intro (w : α) (h : p w) : Exists p

end InductiveExample

/-Two things come for free with every `inductive` declaration:

- the constructors are the *introduction rules* (how to build data);
- Lean automatically generates a *recursor* `Foo.rec`, the
  *elimination rule*.-/

/-*3.1.1 Enumeration Types*-/

/-The simplest inductive types have finitely many constructors with no
arguments. For example, a weekday is exactly one of seven values.-/

inductive Weekday where
  | sunday : Weekday
  | monday : Weekday
  | tuesday : Weekday
  | wednesday : Weekday
  | thursday : Weekday
  | friday : Weekday
  | saturday : Weekday

/-We can also simply write it as below.-/
inductive Weekday' where
  | sunday
  | monday
  | tuesday
  | wednesday
  | thursday
  | friday
  | saturday


#check Weekday.sunday
#check Weekday.tuesday
#check Weekday.rec --The recursor generated automatically.


/-A second enumeration is the built-in `Bool`, whose constructors are
`false` and `true`.-/

#check Bool.false
#check Bool.true
#print Bool

#check Bool.rec


/-To define a function out of an inductive type, we give one branch
per constructor using `match ... with`. In the logic, `match` is
compiled down to the generated recursor; for computation it behaves
like pattern matching in a functional language.-/

def dayNumber (d : Weekday) : Nat :=
  match d with
  | Weekday.sunday => 1
  | Weekday.monday => 2
  | Weekday.tuesday => 3
  | Weekday.wednesday => 4
  | Weekday.thursday => 5
  | Weekday.friday => 6
  | Weekday.saturday => 7

#eval dayNumber Weekday.sunday
#eval dayNumber Weekday.friday


def nextDay (d : Weekday) : Weekday :=
  match d with
  | Weekday.sunday => Weekday.monday
  | Weekday.monday => Weekday.tuesday
  | Weekday.tuesday => Weekday.wednesday
  | Weekday.wednesday => Weekday.thursday
  | Weekday.thursday => Weekday.friday
  | Weekday.friday => Weekday.saturday
  | Weekday.saturday => Weekday.sunday

def prevDay (d : Weekday) : Weekday :=
  match d with
  | Weekday.sunday => Weekday.saturday
  | Weekday.monday => Weekday.sunday
  | Weekday.tuesday => Weekday.monday
  | Weekday.wednesday => Weekday.tuesday
  | Weekday.thursday => Weekday.wednesday
  | Weekday.friday => Weekday.thursday
  | Weekday.saturday => Weekday.friday

theorem next_prev (d : Weekday) : nextDay (prevDay d) = d :=
  match d with
  | Weekday.sunday => rfl
  | Weekday.monday => rfl
  | Weekday.tuesday => rfl
  | Weekday.wednesday => rfl
  | Weekday.thursday => rfl
  | Weekday.friday => rfl
  | Weekday.saturday => rfl

--The `cases` tactic does the same case split in one line:
theorem next_prev' (d : Weekday) : nextDay (prevDay d) = d := by
  cases d <;> rfl -- Equivalently, `cases d` generates one subgoal per constructor, and `rfl`

/-*3.1.2 Constructors with Arguments*-/

/-Constructors may carry data. Compare the standard library types:
- `Prod` has ONE constructor `mk : α → β → Prod α β` (a pair packages
  two values, like a conjunction);
- `Sum` has TWO constructors `inl : α → Sum α β` and
  `inr : β → Sum α β` (a value comes from one side or the other, like
  a disjunction);
- `Option α` has `none` and `some : α → Option α`, modelling a
  result that may be missing.-/

#print Prod --A `structure` is an inductive type with exactly one constructor named *fields*.
-- We will see more about `structure` in Section 3.4.
#check Prod.rec--motive : α × β → Sort u_1

def prod_example (p : Bool × Nat) : Nat :=
  match p with
  | (b, n) => cond b (2 * n) (2 * n + 1)
    --If `b` is true, return `2 * n`; if false, return `2 * n + 1`.


#eval prod_example (true, 3)
#eval prod_example (false, 3)

#print Sum
#check Sum.rec--motive : α ⊕ β → Sort u_1

#print Option
#check Option.rec--motive : Option α → Sort u_1

/-*3.1.3 Types with Recursion*-/
/-The interesting case is when a constructor takes an argument of the
type being defined. The natural numbers are the canonical example:
`zero` is a base element and `succ` maps any natural number to a new
one. This is exactly Peano's axiomatization. Let us inspect the
standard library's definition.-/

#print Nat

#check Nat.rec
#check Nat.recOn --logically equivalent, placing the term `t` first.


/-`List α` is the other fundamental recursive inductive type: `nil`
is the empty list and `cons h t` prepends a head `h : α` to a tail
`t : List α`.-/

#print List
#check List.rec


/-Constructors are *freely generated*: they are injective and have
disjoint ranges. The `injection` tactic cancels constructors or
derives a contradiction from two different constructors being equal.-/

example (m n : Nat) (h : Nat.succ (Nat.succ m) = Nat.succ (Nat.succ n)) : m = n := by
  injection h with h'
  injection h' with h''

example (m : Nat) (h : Nat.succ m = 0) : False := by
  injection h


/-**3.2 Recursion and Termination**-/

/-*3.2.1 Structural Recursion*-/

/-We can define functions using structural recursion on `Nat`.
Generally, structural recursion can only use the parts given by constructors.
For `Nat`, the constructors are `zero` and `succ`.
We can recurse on the argument inside `succ`.-/

def padd (m n : Nat) : Nat :=
  match n with
  | Nat.zero => m
  | Nat.succ n => Nat.succ (padd m n)

--The two defining equations hold by `rfl`:
example (m : Nat) : padd m Nat.zero = m := rfl
example (m n : Nat) : padd m (Nat.succ n) = Nat.succ (padd m n) := rfl

#eval padd 2 3


def pmul (m n : Nat) : Nat :=
  match n with
  | Nat.zero => Nat.zero
  | Nat.succ n => padd (pmul m n) m

#eval pmul 3 4

/-*3.2.2 Well-Founded Recursion*-/

def natDiv (x y : Nat) : Nat :=
  if h : 0 < y ∧ y ≤ x then
    have : x - y < x := Nat.sub_lt (Nat.lt_of_lt_of_le h.1 h.2) h.1
    -- prove `x - y < x` under the assumption `h`
    natDiv (x - y) y + 1
  else 0

#eval natDiv 8 2
#eval natDiv 2 8

/-This definition passes without extra annotations.

However, the recursive argument is `x - y`,
which is not something we get directly from constructors `zero` or `succ`.
So this example is not a structural recursion.
Lean accepts it by well-founded recursion.
-/

/-Essentially we can state the measure and the decreasing proof explicitly with
`termination_by` and `decreasing_by`:

- `termination_by` chooses the measure for termination checking (*lexicographic order* by default).
- `decreasing_by` proves that each recursive call becomes strictly smaller.-/

def natDiv' : Nat → Nat → Nat
  | x, y =>
    if h : 0 < y ∧ y ≤ x then natDiv' (x - y) y + 1 else 0
termination_by x _ => x -- measure is the first argument x; ignore y
--It can be more complicated, e.g. `termination_by x y => (x, y)` for lexicographic order.
decreasing_by -- prove `x - y < x` under the assumption `h`
  exact Nat.sub_lt (Nat.lt_of_lt_of_le h.1 h.2) h.1


/-*3.2.3 What Is Rejected, and Why*-/

/-The following definitions are REJECTED by Lean, because the recursive
call does not decrease in any well-founded order:-/
def loop (n : Nat) : Nat := loop (n + 1) -- rejected
def bad  (n : Nat) : Nat := bad n           -- rejected

/-Why must the system be so strict? If a non-terminating definition were
accepted, we could define a term of `False` and thereby prove ANY
proposition (recall `False.elim` from Lecture 2). The whole logic
would collapse: every statement, true or false, would become provable.

This is not a theoretical worry. `decreasing_by sorry` tells Lean to
*trust* that the calls decrease, without checking. Just like an
`axiom` or a `sorry`, it introduces `sorryAx` and immediately breaks
consistency:-/

def unsound (x : Nat) : Nat :=
  unsound (x + 1)
decreasing_by sorry

#check unsound 0
#print axioms unsound -- [sorryAx]


/-Compare with Lecture 2: `sorry` is a placeholder for an unfinished proof,
and `decreasing_by sorry` a placeholder for an unfinished termination proof.
Neither belongs in a finished formalization.-/



/-**3.3 Proofs by Induction**-/

/-The `induction` tactic applies the recursor to the goal. For a
`Nat` it produces two subgoals:
- the *base case* (`zero`), proved directly;
- the *inductive step* (`succ n`), in which we may use the *induction
  hypothesis* (IH): the statement already proved for `n`.

Let us first record the two defining equations of `padd` as theorems;
both hold by `rfl`. Naming them lets `rw` unfold `padd` one step at a
time, which keeps the proofs short and readable.-/

lemma padd_zero (m : Nat) : padd m Nat.zero = m := rfl
lemma padd_succ (m n : Nat) : padd m (Nat.succ n) = Nat.succ (padd m n) := rfl

theorem padd_zero_left (n : Nat) : padd Nat.zero n = n := by
  induction n with
  | zero => rfl
  | succ n h_k => rw [padd_succ] ; rw [h_k] -- rw [padd_succ, h_k]

theorem padd_succ_left (m n : Nat) : padd (Nat.succ m) n = Nat.succ (padd m n) := by
  induction n with
  | zero => rfl
  | succ n h_k => rw [padd_succ]; rw [h_k]; rw [padd_succ]-- rw [padd_succ, h_k, padd_succ]

theorem padd_comm (m n : Nat) : padd m n = padd n m := by
  induction n with
  | zero => rw [padd_zero, padd_zero_left]
  | succ n h_k => rw [padd_succ, h_k, padd_succ_left]

/-We must pay attention to which variable we induct on in the proof of next theorem.-/
theorem padd_assoc (m n k : Nat) : padd (padd m n) k = padd m (padd n k) := by
  induction k with
  | zero => rfl
  | succ k h_i => rw [padd_succ, h_i, padd_succ, padd_succ]

/- *Lesson:* when a proof does not go through, check which argument the
recursive definition takes. Inducting on `m` here would leave you with
an induction hypothesis about `padd`, not about the recursion step.-/


/-For `List α`, `induction` gives a `nil` base case and a `cons a as`
step with an induction hypothesis for the tail `as`. As with `Nat`,
we state the two defining equations of `List.append` (which recurses
on its first argument) and use them in the proof.-/

example (as bs : List α) : as ++ bs = as ++ bs := rfl

example (as bs cs : List α) : (as ++ bs) ++ cs = as ++ (bs ++ cs) := by
  induction as with
  | nil => rfl
  | cons a as h_k => simp [h_k]

/-A length function on lists, and the fact that append adds lengths.
The `cons` case uses the induction hypothesis `h_k` together with
`Nat.succ_add`.-/

def len : List α → Nat
  | [] => 0
  | _ :: as => Nat.succ (len as)

example (as bs : List α) : len (as ++ bs) = len as + len bs := by
  induction as with
  | nil => simp [len]
  | cons a as h_k => simp [len, h_k, Nat.succ_add]


/-**3.4 Structures and Records**-/

/-*3.4.1 Declaring a Structure*-/

/-A `structure`(or `record`) is an inductive type with exactly one constructor named *fields*.

The `structure` command is a front end:
it generates the type, the constructor `mk`,
a projection for each field, a recursor, and a namespace of the same name.
Structures are the natural way to package mathematical objects
such as points or algebraic structures.

For a point in three-dimensional space we give the three fields names and types.
`@[ext]` registers an extensionality theorem:
two points are equal as soon as their coordinates are.-/

@[ext]
structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

#check Point.mk
#check Point.x
-- Point.mk is the single constructor; x, y, z are fields.
#check Point.ext

/-*3.4.2 Constructing, Accessing and Updating Fields*-/

/-There are several ways to build a `Point`. The named-field form
`{ x := ..., y := ... }` is usually clearest, because the field order
does not matter and Lean can infer the structure type from context.-/

def p : Point where
  x := 2
  y := -1
  z := 4

def p' : Point := ⟨2, -1, 4⟩   --Anonymous constructor
def p'' : Point := Point.mk 2 (-1) 4

/-We can rename the constructor if we wish (`build` instead of `mk`).-/
structure Point' where build ::
  x : ℝ
  y : ℝ
  z : ℝ

#check Point'.build
#check Point'.build 2 (-1) 4

#check p.x--`p.x `is shorthand for `Point.x p`.
#eval p.x

/-We avoid relying on `#eval` for real numbers.
Lean’s real numbers are built from Cauchy sequences.
Some real constructions may be evaluated, but we generally check equalities by proof, such as `rfl`-/

example : p.x = 2 := rfl
example : p.y = -1 := rfl
example : p.z = 4 := rfl

/-The `ext` tactic reduces equality of two structures to equality of
their fields.-/

example (a b : Point) (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  ext
  · exact hx
  · exact hy
  · exact hz

/-`{ p with field := value }` builds a new structure
by overriding some fields and copying the rest from `p`. This is much
more convenient than rebuilding every field by hand.-/

def shifted : Point := { p with y := 3 }
example : shifted.y = -1 := sorry
-- `shifted` is defined as `{ p with y := 3 }`, so `shifted.y` is `3`, not `-1`.
example : shifted.y = 3 := rfl
example : shifted.x = 2 := rfl
example : ({ p with x := 10, z := 0 } : Point).z = 0 := rfl

/-We can define operations on a structure with ordinary `def`s, and
prove their properties with `ext`.-/

def addPoint (a b : Point) : Point :=
  ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

example (a b : Point) : (addPoint a b).x = a.x + b.x := rfl
example (a b : Point) : addPoint a b = addPoint b a := by
  rw [addPoint, addPoint]
  ext <;>
  dsimp <;> --definitional simplification
  apply add_comm

/-*3.4.3 Bundling Data with Constraints*-/

--A structure may carry fields of type `Prop`, imposing constraints on its data.

structure IsLinear (f : ℝ → ℝ) where
  is_additive : ∀ x y, f (x + y) = f x + f y
  preserves_mul : ∀ x c, f (c * x) = c * f x

--A structure may extend another one, adding fields while inheriting the parent's fields.
structure ColorPoint extends Point where
  c : Nat

#check ColorPoint.toPoint
#check ({ x := 1, y := 2, z := 3, c := 0 } : ColorPoint).x

/-So why use `structure` instead of product `ℝ × ℝ × ℝ` or subtype `{ p : ℝ × ℝ × ℝ // ... }`?
Structures give custom names to components and hide the underlying representation:
proofs that use only the interface survive a change of representation,
and `extends` lets us build hierarchies in which theorems about a parent apply to its children.-/

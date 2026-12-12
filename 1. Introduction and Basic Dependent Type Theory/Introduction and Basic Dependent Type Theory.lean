import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
/-# 1. Introduction and Basic Dependent Type Theory-/

/-**1.1 Sections and Namespaces**-/

/-Before we dive into official contents, we first need tools to organize our Lean code.
`section` manages local assumptions and their scope,
while `namespace` manages names to avoid collisions.
They are basic infrastructure we will use repeatedly.

`section`
- Controls the scope of local assumptions such as `variable`.
- Inside a section, `variable`s are automatically added as arguments to definitions and theorems.
- When the section ends, those variables disappear.
- `section` does not change names. It manages local context.

`namespace`
- Controls the naming of constants.
- Definitions inside `namespace Foo` get the full name `Foo.bar`.
- It prevents name collisions when different people define things with the same short name.
- `namespace` does **not** automatically add parameters.
- `open Foo` brings the names inside `Foo` into the current scope so you can write `bar`
  instead of `Foo.bar`.

Here are som examples:-/

namespace MyNat
def double (x : Nat) : Nat := 2 * x
end MyNat

#check MyNat.double
#check double

open MyNat
#check double

section A
variable (a : ℕ)
#check a
theorem test : a = a := by rfl
#check test
end A

#check test
#check a


/-**1.2 Terms, Types and Universes**-/

/-*1.2.1 Simple Types*-/

/-Every expression in Lean has a type. The machine is obsessed with types.
Let's define some basic terms and check their types using `#check`.-/

-- m is a natural number (Type: Nat)
def m : Nat := 1

-- b1 and b2 are Booleans (Type: Bool)
/-
`Bool` is an inductive type with exactly two constructors:
 `true` and `false`.
 Unlike `Prop` (which governs mathematical propositions),
 `Bool` is for computation.
-/
def b1 : Bool := true
def b2 : Bool := false

#check m
#check b1

-- Logical operations on `Bool` (using && for AND, || for OR)
#check b1 && b2
#check b1 || b2

/-`#eval` forces the machine to *compute* the value,
rather than just checking the type.
-/
#eval m + 2
#eval b1 && b2

/-
In Lean, `P : Prop` represents a proposition.
`Prop` is about whether a proof exists, not whether we can compute its truth value.

Lean’s base logic is constructive: it does NOT assume the law of excluded middle (`P ∨ ¬ P`).
Adopting excluded middle (classical logic) does NOT give us an algorithm to decide `P`.

What do we mean by "no algorithm"?
There is no uniform, mechanical procedure guaranteed to terminate in finitely many steps:
given the inputs of the proposition, the procedure always outputs true or false.

Decidable `P` means there is a computable decision procedure for `P`, returning true or false.
The `decide` tactic looks for a Decidable instance and runs that procedure to close the goal.-/

example : 3 < 5 := by decide

example : ∃ n : ℕ, n > 100 ∧ n % 7 = 0 := by decide

/-*1.2.2 Function Types and Product Types*-/

/-Types can also be constructed.
Here we see function types (`→`) and product types (`×`).-/
#check Nat → Nat
#check Nat × Nat

-- Applying functions
#eval Nat.succ m
#eval Nat.add 5 2

-- Accessing components of a Pair
#check (5, 9).1
#check (5, 9).2

/-*1.2.3 Types as Objects*-/

/- There are 3 layers in Lean:
1. Term: object, element, proof. e.g. `5`, `Nat`, `h : P`
2. Type: a collection / classification for terms. e.g. `ℕ`, `Prop`, `Bool`
3. Sort (also called Universe): the "type of types".
   - `Sort u` is the general form.
   - `Prop` = `Sort 0` : universe of propositions
   - `Type u` = `Sort (u + 1)` : universes for data types

Hierarchy:
`Prop : Type 0` (shorthandly, `Type`)
`Type 0 : Type 1`
`Type 1 : Type 2`
`Type 2 : Type 3`
...
`Sort u : Sort (u + 1)`

Why this stratified hierarchy?
Avoid Russell’s paradox: there cannot be a "type of all types" that contains itself.

Here are som examples:-/

#check Nat
#check Bool
#check Prop
#check Sort 0

#check Type
#check Sort 1

#check Type 1
#check Sort 2


/-**1.3 Functions**-/

/-*1.3.1 Function with One Variable*-/

/-We start with the simplest `function` type.
Recall the definition of `function` in mathematics:
Given two sets `A` and `B`, a function `f` from `A` to `B` associates
each element `a ∈ A` a unique element `f (a) ∈ B`. The notation is `f : A → B`.
Tips: You can type `→` by using `\to`.

In Lean, the situation is similar.
Given two types `α` and `β`,
a `function type` from `α` to `β` is denoted as `α → β`,
which means that any term of type `α` can be mapped to a term of type `β`
using the function of this type.

Extra vocabulary we need:
- Explicit arguments `(x : A)`:
   You must supply this argument manually when you call the function.

- Implicit arguments `{x : A}`:
   Lean tries to infer this argument automatically from context.
   You do not write it out most of the time.
   If you want to give it explicitly, use `@`.
-/

variable (α β : Type)
variable (a : α)
variable (f : α → β)

/-Currying (we will go into more detail in section 1.3.2.):
At this stage, all primitive functions in Lean take ONLY one argument.
When we write `β → α → β`, it is parsed as `β → (α → β)`.
A function takes the first input, then returns a new function waiting for the second input.-/

#check α → β  -- `α → β` is the `type` of all functions from α to β.
#check f      -- `f` is a `term`.
#check f a    -- `f a` is a `term` after applying f to a.

/-But how do we construct a function? We only have the function type so far.

In math, `f : ℕ → ℝ, n ↦ sin n`.
We introduce an arbitrary element `n` from the domain, then give the formula for the output.
`↦` means "maps to", type with `\mapsto`.

Lean works the same way: we use lambda abstraction `fun` / `λ`.
`fun n => body` : introduce a bound variable `n`, then write the expression for the result.
`λ` is just a shorthand for `fun`.

Actually, `fun` / `λ` here comes directly from *λ-calculus*.
λ-calculus, invented by Church, is a formal system for studying functions.
`λ x . M` in lambda calculus means: a function that takes `x` and returns `M`.

But one difference:
Plain *untyped λ-calculus* has no types.
Lean uses *typed λ-calculus* (with dependent types).
Every lambda term in Lean has a type.

In conclusion, `=>` ↔ `↦` and `fun` ↔ `λ`.

Here are some difference forms to define the functions:-/

def g  : Nat → Nat := fun n => n * 2
def g₀ : Nat → Nat := fun (n : Nat) => n * 2
def g₁ := fun n => n * 2
def g₂ : Nat → Nat := fun n ↦ n * 2
def g₃ : Nat → Nat := λ n => n * 2

#check g
#check g 1
#eval g 1

/-Return to explicit and implicit parameters to show the difference.-/

def h_explicit (α β : Type) (b : β) (a : α) : β := b
def h_implicit {α β : Type} (b : β) (a : α) : β := b

#check h_explicit
#check h_implicit

/-*1.3.2 Multivariable Functions*-/

/-Let's start with functions with `2` variables.
In mathematics, a function of 2 variables usually means a map `f : A × B → C`,
where `A, B` and `C` are certain sets, and `A × B` is the Cartesian product of `A` and `B`,
which means that the collection of all ordered pairs `(a,b)`, with `a ∈ A` and `b ∈ B`.
In Lean, we can also do this:
-/

variable (γ : Type)
variable (f' : α × β → γ)
-- This is called an *uncurried function*.

/-So, what's the better solution in Lean? Let's look into a more concrete example:
`f : Nat × Nat → Nat, (m , n) ↦ m * n`
If we `fix the first variable`, in other words,
`the value of the first coordinate is determined` (let's just say the first coordinate is `3`),
then we get an one variable function: `f3 : Nat → Nat, n ↦ 3 * n`
Now, since `3` can be replaced by any natural number `n`,
we actually get a function from `Nat` to `Nat → Nat`, that is,-/
#check Nat → (Nat → Nat)
/- This is called a *curried function*:
To provide the input of a function with 2 variables,
it is equivalent to provide the first coordinate, then the second coordinate.
-/

example : (Nat → Nat → Nat) = (Nat → (Nat → Nat)) := rfl
def h : Nat → (Nat → Nat) := fun m ↦ (fun n ↦ m * n)
def h' : Nat → Nat → Nat := fun m n ↦ m * n
#check h
#check h 3
#check h 3 4
#eval h 3 4

/-Be careful, `Nat → Nat → Nat → Nat → Nat` means `Nat → (Nat → (Nat → (Nat → Nat)))`!
On the other hand, `fun m ↦ (fun n ↦ m * n)` can be simply written as `fun m n ↦ m * n`.-/

-- Now you know how to define a function with 2 variables in Lean. The multivariable case is similar:
def h'' : Nat → Nat → Nat → Nat → Nat := fun x1 x2 x3 x4 ↦ (x1 + x2) * x3 - x4
#eval h'' 4 3 2 1   -- (4 + 3) * 2 - 1 = 13

/-*1.3.3 Dependent Functions*-/

#check 6 > 5
#check 0 > 5

variable (p1 : 6 > 5) (p2 : 0 > 5)

theorem p : 6 > 5 := by exact Nat.lt_add_one 5
theorem q : 0 > 5 := sorry

/-Both `6 > 5` and `0 > 5` are propositions (types in `Prop`).
`#check` only verifies that the expression is a well-formed type.
It does NOT check whether the proposition is true.

Curry–Howard correspondence recap:
Proposition ↔ Type
Proof of the proposition ↔ Term of that type

- `6 > 5`: This type is inhabited.
  We can construct a term (a proof) of this type, so the statement is true.
- `0 > 5`: This type is uninhabited.
  There is no possible proof / term with this type.
  We may write `variable (p2 : 0 > 5)` to assume such a proof exists,
  but we cannot actually produce one.
  This can leads to a `False` term, and everything is implied by `False`. This is dangerous.

Nevertheless, for every `n : Nat`, you have a type `n > 5`,
and for different `n`, these types `n > 5` are different.
-/

/-Now, let's consider a new one: for every `n : Nat`, we consider the claim `n ≥ 0`.
It is trivally true for any `n : Nat`.
So for any `n : Nat`, we have a term of type `n ≥ 0`.
This means that we have a "function" from type `Nat` to `~~~`,
where `~~~` (`n ≥ 0`) depends on the actual value of the input of this function (`n`).
-/

theorem fn : (n : Nat) → (n ≥ 0) := fun n ↦ Nat.zero_le n
theorem fn' : (n : Nat) → (n < 0) := sorry

/-Function like this is called a *dependent function*, that is,
the type it `maps to` is related to the value of its input.-/


-- Let's consider another example.
/-Mathematically speaking,
an `n`-dimensional vector is an ordered tuple of `n` elements `(x₁,x₂,⋯,xₙ)`,
where each element is a real number.
We can also view an `n`-dimensional vector as a function `f: {0, 1, ⋯, n-1} → ℝ`.
How do we realize this in Lean?
For any `n : Nat`, Lean provides a type `Fin n`, which stands for `{0, 1, ⋯, n-1}`.
Therefore, a `5`-dimensional vector over `ℝ` has type:
-/
#check Fin 5 → ℝ

/-If we want to define the `n`-dimensional vector over ℝ for arbitrary `n : Nat`,
we get the following type, which is a *dependent function type*:
-/
#check (n : Nat) → (Fin n → ℝ)
variable (vec : (n : Nat) → (Fin n → ℝ)) -- vec maps `n` to the type of `n`-dimensional vector over `ℝ`
#check vec 5 -- Type for 5-dimensional vector over ℝ

/-*1.3.4 Related Tactics*-/

-- 1.`intro`
-- To define f : ℕ → ℝ, n ↦ sin n, we introduce an arbitrary n : ℕ and give the formula.
def g' : Nat → Nat := fun n => n * 2

-- Tactic version: `intro` brings in the input
def g_tac : Nat → Nat := by
  -- Goal: produce a function ℕ → ℕ
  intro n
  -- Now goal: give a Nat value
  exact n * 2

-- Multiple arguments: `Nat → Nat → Nat` means `Nat → (Nat → Nat)`
def gmul : Nat → Nat → Nat := by
  intro m
  intro n
  exact m * n

-- We can introduce several variables at once
def gmul' : Nat → Nat → Nat → Nat := by
  intro m n l
  exact m * n + l

-- Dependent functions work the same way
def fn'' : (n : Nat) → (n ≥ 0) := by
  intro m
  -- Goal: prove m ≥ 0
  exact Nat.zero_le m


-- 2.`funext` (function extensionality)
-- Two functions are equal iff they agree on all inputs: ∀ x, f x = g x
example : (fun (n : Nat) ↦ 2 * n) = (fun (n : Nat) ↦ n + n) := by
  funext x
  exact Nat.two_mul x
-- `fun n ↦ ...` is an anonymous / lambda function.


-- 3.`apply_fun`
-- Given h : x = y and f, we get f x = f y
example (x y : Nat) (h : x = y) : x * x = y * y := by
  apply_fun (fun n ↦ n * n) at h
  exact h

-- Alternative proof exercise
example (x y : Nat) (h : x = y) : x * x = y * y := by
  sorry

-- Using `apply_fun` on the goal: it requires f to be injective
example (x y : Nat) (f : Nat → Nat) (h : f x = f y) : x = y := by
  apply_fun f
  · exact h
  · sorry -- Need injectivity of f

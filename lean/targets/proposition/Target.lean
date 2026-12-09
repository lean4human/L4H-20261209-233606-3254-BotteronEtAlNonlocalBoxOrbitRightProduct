import Mathlib

open scoped BigOperators

abbrev L4HNonlocalBoxOrbit.Box := Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ

open L4HNonlocalBoxOrbit

noncomputable def L4HNonlocalBoxOrbit.PR : Box :=
  fun a b x y => if a + b = x * y then 1 / 2 else 0

noncomputable def L4HNonlocalBoxOrbit.P0 : Box :=
  fun a b _ _ => if a = 0 ∧ b = 0 then 1 else 0

noncomputable def L4HNonlocalBoxOrbit.P1 : Box :=
  fun a b _ _ => if a = 1 ∧ b = 1 then 1 else 0

noncomputable def L4HNonlocalBoxOrbit.SR : Box := (1 / 2 : ℝ) • (P0 + P1)

noncomputable def L4HNonlocalBoxOrbit.Ibox : Box := fun _ _ _ _ => 1 / 4

/-- The product induced by the Brunner–Skrzypczyk wiring. -/
noncomputable def L4HNonlocalBoxOrbit.boxProd (P Q : Box) : Box :=
  fun a b x y =>
    ∑ a1 : Fin 2, ∑ a2 : Fin 2, ∑ b1 : Fin 2, ∑ b2 : Fin 2,
      P a1 b1 x y * Q a2 b2 (x * a1) (y * b1) *
        (if a = a1 + a2 then 1 else 0) * (if b = b1 + b2 then 1 else 0)

noncomputable def L4HNonlocalBoxOrbit.chsh (P : Box) : ℝ :=
  (1 / 4) * ∑ a : Fin 2, ∑ b : Fin 2, ∑ x : Fin 2,
    ∑ y : Fin 2 with a + b = x * y, P a b x y

inductive L4HNonlocalBoxOrbit.Paren where
  | leaf
  | node (l r : Paren)

def L4HNonlocalBoxOrbit.Paren.size : Paren → ℕ
  | .leaf => 1
  | .node l r => l.size + r.size

noncomputable def L4HNonlocalBoxOrbit.eval (P : Box) : Paren → Box
  | .leaf => P
  | .node l r => boxProd (eval P l) (eval P r)

def L4HNonlocalBoxOrbit.orbit (k : ℕ) (P : Box) : Set Box :=
  {Q | ∃ t : Paren, t.size = k ∧ Q = eval P t}

/-- At each step a fresh copy of P is multiplied on the right. -/
noncomputable def L4HNonlocalBoxOrbit.rightPow (P : Box) : ℕ → Box
  | 0 => P
  | 1 => P
  | k + 2 => boxProd (rightPow P (k + 1)) P

def wishpool_target_prop : Prop :=
  ∀ P : L4HNonlocalBoxOrbit.Box,
    P ∈ convexHull ℝ {L4HNonlocalBoxOrbit.PR, L4HNonlocalBoxOrbit.SR, L4HNonlocalBoxOrbit.Ibox} →
    3 / 4 ≤ L4HNonlocalBoxOrbit.chsh P → ∀ k : ℕ, 2 ≤ k →
    ∀ Q ∈ L4HNonlocalBoxOrbit.orbit k P,
      L4HNonlocalBoxOrbit.chsh Q ≤ L4HNonlocalBoxOrbit.chsh (L4HNonlocalBoxOrbit.rightPow P k)

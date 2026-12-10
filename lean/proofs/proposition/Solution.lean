-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Quantum.Entanglement.NonlocalBoxOrbitRightProduct

open D5.S3.Quantum.Entanglement

private def upstreamParen : L4HNonlocalBoxOrbit.Paren → NonlocalBoxOrbitRightProduct.Paren
  | .leaf => .leaf
  | .node l r => .node (upstreamParen l) (upstreamParen r)

private theorem upstreamParen_size (t : L4HNonlocalBoxOrbit.Paren) :
    (upstreamParen t).size = t.size := by
  induction t with
  | leaf => rfl
  | node l r ihL ihR =>
    simp only [upstreamParen, NonlocalBoxOrbitRightProduct.Paren.size,
      L4HNonlocalBoxOrbit.Paren.size, ihL, ihR]

private theorem upstreamParen_eval (P : L4HNonlocalBoxOrbit.Box) (t : L4HNonlocalBoxOrbit.Paren) :
    NonlocalBoxOrbitRightProduct.eval P (upstreamParen t) = L4HNonlocalBoxOrbit.eval P t := by
  induction t with
  | leaf => rfl
  | node l r ihL ihR =>
    simp only [upstreamParen, NonlocalBoxOrbitRightProduct.eval, L4HNonlocalBoxOrbit.eval,
      ihL, ihR] <;> rfl

private theorem upstreamRightPow (P : L4HNonlocalBoxOrbit.Box) (k : ℕ) :
    NonlocalBoxOrbitRightProduct.rightPow P k = L4HNonlocalBoxOrbit.rightPow P k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n _ih ih =>
    simp only [NonlocalBoxOrbitRightProduct.rightPow, L4HNonlocalBoxOrbit.rightPow, ih] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro P hP hCHSH k hk Q hOrbit
  obtain ⟨t, ht, hQ⟩ := hOrbit
  have hUpstream : Q ∈ NonlocalBoxOrbitRightProduct.orbit k P :=
    ⟨upstreamParen t, (upstreamParen_size t).trans ht, hQ.trans (upstreamParen_eval P t).symm⟩
  have hMax := NonlocalBoxOrbitRightProduct.result P hP hCHSH k hk Q hUpstream
  rw [upstreamRightPow P k] at hMax
  exact hMax

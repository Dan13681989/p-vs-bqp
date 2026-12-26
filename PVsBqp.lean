import Qatlib
open Turing

def Problem := List Bool → Bool

def InP (L : Problem) : Prop :=
  Nonempty (TM2ComputableInPolyTime
    (α := List Bool) (β := Bool)
    (αΓ := Bool) (βΓ := Bool)
    (fun x => x) (fun b => [b]) L)

/-! ### Uniform quantum circuits -/

abbrev BasisState (n : ℕ) := Fin n → Bool
abbrev QVec (n : ℕ) := BasisState n → ℂ

inductive GateCode : Type where
  | H : ℕ → GateCode
  | CNOT : ℕ → ℕ → GateCode
  | Toffoli : ℕ → ℕ → ℕ → GateCode

noncomputable def applyH (i : ℕ) {n : ℕ} (ψ : QVec n) : QVec n :=
  fun b =>
    if h : i < n then
      let b0 := Function.update b ⟨i, h⟩ false
      let b1 := Function.update b ⟨i, h⟩ true
      if b ⟨i, h⟩ then (ψ b0 - ψ b1) / (Real.sqrt 2 : ℂ)
      else (ψ b0 + ψ b1) / (Real.sqrt 2 : ℂ)
    else ψ b

noncomputable def applyCNOT (i j : ℕ) {n : ℕ} (ψ : QVec n) : QVec n :=
  fun b =>
    if h : i < n ∧ j < n then
      if b ⟨i, h.1⟩ then ψ (Function.update b ⟨j, h.2⟩ (!b ⟨j, h.2⟩)) else ψ b
    else ψ b

noncomputable def applyToffoli (i j k : ℕ) {n : ℕ} (ψ : QVec n) : QVec n :=
  fun b =>
    if h : i < n ∧ j < n ∧ k < n then
      if b ⟨i, h.1⟩ ∧ b ⟨j, h.2.1⟩ then
        ψ (Function.update b ⟨k, h.2.2⟩ (!b ⟨k, h.2.2⟩))
      else ψ b
    else ψ b

noncomputable def applyGate {n : ℕ} (g : GateCode) (ψ : QVec n) : QVec n :=
  match g with
  | .H i => applyH i ψ
  | .CNOT i j => applyCNOT i j ψ
  | .Toffoli i j k => applyToffoli i j k ψ

abbrev QCircuit := List GateCode

noncomputable def applyCircuit {n : ℕ} (C : QCircuit) (ψ : QVec n) : QVec n :=
  C.foldl (fun ψ g => applyGate g ψ) ψ

noncomputable def embedInput (x : List Bool) : BasisState (x.length + 1) :=
  fun i => if h : i.val < x.length then x[i.val] else false

noncomputable def inputState (x : List Bool) : QVec (x.length + 1) :=
  fun b => if b = embedInput x then 1 else 0

noncomputable def acceptProb (C : QCircuit) (x : List Bool) : ℝ :=
  ∑ b : BasisState (x.length + 1),
    if b ⟨x.length, Nat.lt_succ_self _⟩
    then Complex.normSq (applyCircuit C (inputState x) b)
    else 0

/-! ### Uniformity via a polynomial-time Turing machine -/

def encodeNatU : ℕ → List Bool
  | 0 => []
  | n + 1 => true :: encodeNatU n

def encodeGateCode : GateCode → List Bool
  | .H i => false :: encodeNatU i
  | .CNOT i j => true :: false :: encodeNatU i ++ [false] ++ encodeNatU j
  | .Toffoli i j k => true :: true :: encodeNatU i ++ [false] ++ encodeNatU j ++ [false] ++ encodeNatU k

def encodeCircuit : QCircuit → List Bool
  | [] => []
  | g :: gs => encodeGateCode g ++ [true, true] ++ encodeCircuit gs

def IsUniform (F : ℕ → QCircuit) : Prop :=
  Nonempty (TM2ComputableInPolyTime
    (α := ℕ) (β := QCircuit)
    (αΓ := Bool) (βΓ := Bool)
    encodeNatU encodeCircuit F)

def InBQP (L : Problem) : Prop :=
  ∃ (F : ℕ → QCircuit) (p : Polynomial ℕ),
    (∀ n, (F n).length ≤ p.eval n) ∧
    IsUniform F ∧
    ∀ x : List Bool, |acceptProb (F x.length) x - (if L x then 1 else 0)| ≤ 1/3

def P_eq_BQP : Prop := ∀ L : Problem, InP L ↔ InBQP L

theorem p_ne_bqp : ¬ P_eq_BQP := by
  sorry

/-! ### NP -/

def pairEnc : List Bool × List Bool → List Bool
  | (x, w) => x ++ [true, false, true] ++ w

def InNP (L : Problem) : Prop :=
  ∃ (V : List Bool × List Bool → Bool) (p : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime
      (α := List Bool × List Bool) (β := Bool)
      (αΓ := Bool) (βΓ := Bool)
      pairEnc (fun b => [b]) V) ∧
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true)

def P_eq_NP : Prop := ∀ L : Problem, InP L ↔ InNP L

theorem p_ne_np : ¬ P_eq_NP := by
  sorry

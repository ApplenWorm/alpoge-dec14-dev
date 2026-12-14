module
public import P.M43522
public import P.M64423
public import P.M19127
public import P.M13905
public import P.M64247
public import P.M22454
public import P.M29584

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w903466 w904492

section w206673
open Polynomial

theorem w746638 {K : Type} [Field K] (s : OnePoint K) : v749107 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [v749107]
  | coe a => simp [v749107]

theorem w902794 {K : Type} [Field K] (α β : K) (n : ℕ) :
    w165934 (C α * X + C β) n (n + 1) = w271316 α β n := by
  ext i j
  simp only [w165934, w271316, add_mul, mul_assoc, ← pow_succ', coeff_add, coeff_C_mul, coeff_X_pow,
    mul_ite, mul_one, mul_zero]

theorem v795985.w939893 {K : Type} [Field K] {N : w322504.{0} K} {a : w889322 N} (h : a.v795985) :
    ∀ (m : ℕ) (l : Fin m → K × K), (∀ i, l i ≠ 0) → ∀ e : ℕ,
      (a (e + m)).v663963 (w165934 (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m)) = a e := by
  intro m
  induction m with
  | zero =>
    intro l _ e
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    show (a e).v663963 (w165934 (1 : K[X]) e e) = a e
    rw [w042289.w672041, v747052.Sub.w814341]
  | succ m ih =>
    intro l hl e
    have w795580 : (∏ i : Fin m, (C (l i.succ).1 * X + C (l i.succ).2)).natDegree + e ≤ e + m := by
      have := (w151658.w632414 (fun i : Fin m => l i.succ) fun i => hl _).v951357
      omega
    rw [Fin.prod_univ_succ, ← w042289.w250377 _ w795580, ← v747052.Sub.v915491]
    show ((a (e + m + 1)).v663963 (w165934 (C (l 0).1 * X + C (l 0).2) (e + m) (e + m + 1))).v663963 _ = a e
    rw [w902794, h _ _ _ (hl 0)]
    exact ih _ (fun i => hl _) e

theorem v795985.w910575 {K : Type} [Field K] {N : w322504.{0} K} {a : w889322 N} (h : a.v795985) : a.w002886 = a := by
  funext e
  refine le_antisymm ?_ (w151658.w999519 a e)
  exact iSup_le fun m => iSup_le fun l => iSup_le fun hl => (v795985.w939893 h m l hl e).le


theorem w684477 {K : Type} [Field K] {N : w322504.{0} K} {a : w889322 N} (h : a.v813164) {ρ : ℝ}
    (hlg : ∀ e : ℕ, w322504.w553964 (a e) ≤ e * ρ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    w322504.w553964 (M := N) ((a e).map (w781849 p e)) ≤ ρ := by
  set L := w322504.w553964 (M := N) ((a e).map (w781849 p e))
  have step : ∀ j : ℕ, w322504.w553964 (a (e + j)) + L ≤ w322504.w553964 (a (e + j + 1)) := by
    intro j
    have h1 := w151658.w607057 (M := N) hp (a (e + j + 1))
    have h2 : a (e + j) ≤ (a (e + j + 1)).v663963 (w271316 p.2 (-p.1) (e + j)) :=
      v747052.Sub.w122697.1 (h _ _ _)
    have h3 : (a e).map (w781849 p e) ≤ (a (e + j + 1)).map (w781849 p (e + j + 1)) :=
      w151658.w259485 h hp (by omega)
    have h4 := w322504.w168669 h2
    have h5 := w322504.w168669 h3
    linarith
  have ind : ∀ j : ℕ, j * L + w322504.w553964 (a e) ≤ w322504.w553964 (a (e + j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := step j
      have h' : w322504.w553964 (a (e + (j + 1))) = w322504.w553964 (a (e + j + 1)) := rfl
      push_cast
      linarith
  have hj : ∀ j : ℕ, (j : ℝ) * L ≤ (e + j) * ρ := by
    intro j
    have := ind j
    have := hlg (e + j)
    have := w322504.w847496 (a e)
    push_cast at *
    linarith
  by_contra hc
  rw [not_le] at hc
  obtain ⟨j, hj'⟩ := exists_nat_gt ((e * ρ) / (L - ρ))
  have hpos : 0 < L - ρ := by linarith
  have := hj j
  rw [div_lt_iff₀ hpos] at hj'
  nlinarith

end w206673


namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

theorem w516836 {κ : Type} [Fintype κ] : Z.red (⊥ : M.Sub κ) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := w322504.w367611 hlt
  rw [Z.w884336, w322504.w629957, w322504.w629957] at h
  exact lt_irrefl _ h

theorem w448959 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ') :
    Z.red (S.v663963 (toF t)) ≤ (Z.red S).v663963 (t.map ι) :=
  v747052.Sub.w122697.1 ((Z.w738573 t _).trans (Z.red.monotone (v747052.Sub.w122697.2 le_rfl)))

theorem w177380 {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    Z.red (w264436 U) = w264436 fun j => Z.red (U j) := by
  classical
  have hle : Z.red (w264436 U) ≤ w264436 fun j => Z.red (U j) := by
    refine le_iInf fun j => ?_
    let t : Matrix Unit J O := Matrix.of fun _ i => if i = j then 1 else 0
    have ht : toF t = (fun (_ : Unit) i => if i = j then (1 : 𝔽) else 0) := by
      ext _ i; simp only [t, toF, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
    have ht' : t.map ι = (fun (_ : Unit) i => if i = j then (1 : w637941 P) else 0) := by
      ext _ i; simp only [t, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
    refine (Z.red.monotone (iInf_le _ j)).trans ?_
    have := Z.w448959 t (U j)
    rw [ht, ht'] at this
    exact this
  refine w042289.w260732 hle (le_of_eq ?_)
  rw [Z.w884336, w918782, w918782]
  exact Finset.sum_congr rfl fun j _ => Z.w884336 _

theorem w516638 {𝔟 : w657597 M} (h : 𝔟.w015542) :
    (Z.w692982 𝔟).w015542 ∧ (Z.w692982 𝔟).v857391 = 𝔟.v857391 ∧ (Z.w692982 𝔟).v201174 ≤ 𝔟.v201174 ∧
      ∀ e, Z.w682873 𝔟 e ≤ (Z.w692982 𝔟).b e := by
  have h0 : w322504.w553964 (𝔟.b 0) = 0 := w151658.w207618 _
  have hle : ∀ e : ℕ, w322504.w553964 (Z.w682873 𝔟 e) ≤ e * 𝔟.v857391 := by
    intro e
    have := 𝔟.w934474 (Nat.zero_le e)
    simp only [w682873, Z.w884336]
    simp only [Nat.cast_zero, zero_mul, h0] at this
    linarith
  have w000881 : ∀ s e, w322504.w553964 (M := R) ((Z.w682873 𝔟 e).map (w781849 (v749107 s) e)) ≤ 𝔟.v857391 :=
    fun s e => w684477 (Z.w458811 𝔟) hle (w746638 s) e
  have hlg : ∀ e : ℕ, e * 𝔟.v857391 - 𝔟.v201174 ≤ w322504.w553964 (Z.w682873 𝔟 e) := by
    intro e
    simp only [w682873, Z.w884336]
    have := le_ciSup h e
    unfold w657597.v201174
    linarith
  obtain ⟨h1, h2, h3, h4, -⟩ := w657597.w602428 (Z.w458811 𝔟) 𝔟.v857391 𝔟.v201174 w000881 hlg
  exact ⟨h1, h2, h3, h4⟩

theorem w098200 {𝔟 w359321 : w657597 M} (h : 𝔟 ≤ w359321) : Z.w692982 𝔟 ≤ Z.w692982 w359321 := by
  rw [w657597.v186788]
  intro e
  show (Z.w682873 𝔟).w002886 e ≤ (Z.w682873 w359321).w002886 e
  rw [w151658.w540107, w151658.w540107]
  refine iSup_mono fun x => ?_
  exact v747052.Sub.v698166 _ (Z.red.monotone (w657597.v186788.1 h _))

theorem w074322 (S : M.Sub Unit) : Z.w692982 (w657597.const S) = w657597.const (Z.red S) := by
  have w887369 : Z.w682873 (w657597.const S) = (w657597.const (Z.red S)).b := by
    funext e
    exact Z.w177380 _
  apply w657597.ext
  show (Z.w682873 (w657597.const S)).w002886 = _
  rw [w887369]
  exact v795985.w910575 (w657597.const (Z.red S)).sat

end w507421

end w883580.Field

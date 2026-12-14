module
public import P.M38815

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961.w080701
namespace w097391
open w903466 v767560 w904492 v747052.Sub w322504
variable {K : Type} [Field K] {M : w322504.{0} K}

abbrev w271977 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R q : ℕ) : M.Sub (w007973 q) :=
  w582376 q (v522024.v347674 g fun j => z.step (R - j))

theorem w624561 {e : ℕ} {A : M.Sub (Fin e)} {a : ℕ → ℝ} (h : w553964 A = ∑ j ∈ Finset.range e, a j) :
    w224881 A = ∑ j ∈ Finset.range e, (M.v296260 - a j) := by
  rw [w224881, h, w038050, Fintype.card_fin, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

theorem w443410 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : w327685 z R) {q : ℕ}
    (hq : 2 * R ≤ q) : w224881 (w271977 g z R q) = q * w418327 z R - w287016 z R := by
  refine (w667788 _ _).trans ((Finset.sum_congr rfl fun d _ => w624561 ?_).trans (w683273 hz hq))
  rw [v522024.v347674, w042289.w669972 (w042289.w489767 (w879700 hg _)), w918782,
    Fin.sum_univ_eq_sum_range (fun j => w553964 (z.step (R - j)))]

variable [Infinite K]

theorem w000704 {k : ℕ} (D : v999155 M k) {s : K × K} (hs : s ≠ 0) {q : ℕ} (hq : 2 * D.w492462 ≤ q) :
    ∑ v, w224881 (w271977 (D.g v) (D.z v) (D.R v) q) - w224881 (⨅ v, w271977 (D.g v) (D.z v) (D.R v) q) =
      w287016 (D.v565840.v892529 s) D.w492462 - ∑ v, w287016 (D.z v) (D.R v) := by
  have hR v : 2 * D.R v ≤ q :=
    (Nat.mul_le_mul_left 2 (Finset.single_le_sum (by simp) (Finset.mem_univ v))).trans hq
  rw [Finset.sum_congr rfl fun v _ => w443410 (D.det v) (D.int v) (hR v), w239054, w667788]
  simp only [show ∀ e, (⨅ v, v522024.v347674 (D.g v) (fun j => (D.z v).step (D.R v - j)) e) = D.w915440 e from fun _ => rfl]
  rw [Finset.sum_congr rfl fun d _ => w624561 (D.w933723 hs (d + 1)), w683273 (D.w093978 hs) hq]
  rw [show w418327 (D.v565840.v892529 s) D.w492462 = ∑ v, w418327 (D.z v) (D.R v) by simp only [w418327, D.w818702 hs, v999155.w492462,
    Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_mul], Finset.sum_sub_distrib, Finset.mul_sum]
  ring

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

omit [Infinite K] in
theorem w596179 : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])

theorem w032496 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, w327685 (y t) R) {q : ℕ}
    (hq : 2 * ((p + 1) * R) ≤ q) :
    ∑ t, w224881 (w271977 (w004295 (v343061 p t)) (y t) R q) - w224881 (⨅ t, w271977 (w004295 (v343061 p t)) (y t) R q) =
      w287016 (w674138 (w977391 p K) (w252820 p y) R OnePoint.infty) ((p + 1) * R) - ∑ t, w287016 (y t) R := by
  classical
  let σ : OnePoint (ZMod p) ≃ ↥(w977391 p K) := Equiv.ofBijective
    (fun t => ⟨v343061 p t, Finset.mem_map_of_mem _ (Finset.mem_univ t)⟩)
    ⟨fun t t' h => (v343061 p).injective (congrArg Subtype.val h), fun w => by
      obtain ⟨t, -, ht⟩ := Finset.mem_map.1 w.2
      exact ⟨t, Subtype.ext ht⟩⟩
  let e : Fin (w977391 p K).card ≃ OnePoint (ZMod p) := (w977391 p K).equivFin.symm.trans σ.symm
  have he v : ((w977391 p K).equivFin.symm v).1 = v343061 p (e v) := (congrArg Subtype.val (σ.apply_symm_apply _)).symm
  set D := w272594 (w977391 p K) (w252820 p y) R with hD
  have hg v : D.g v = w004295 (v343061 p (e v)) := by simp only [D, w272594, he]
  have hz v : D.z v = y (e v) := by
    simp only [D, w272594, he, w252820, Function.leftInverse_invFun (v343061 p).injective (e v), (hy (e v)).w381057]
  have hR v : D.R v = R := rfl
  have w181890 : D.w492462 = (p + 1) * R := by
    change ∑ _ : Fin (w977391 p K).card, R = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, w977391, Finset.card_map, Finset.card_univ,
      w596179]
  have key := w000704 D (w420380 (OnePoint.infty : OnePoint K)) (q := q) (by rw [w181890]; exact hq)
  simp only [hg, hz, hR, w181890] at key
  rw [w674138, ← hD]
  convert key using 2 <;> try exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  · exact congrArg w224881 (e.iInf_comp (g := fun t => w271977 (w004295 (v343061 p t)) (y t) R q)).symm
  · push_cast; ring

end w097391
end w357961.w080701

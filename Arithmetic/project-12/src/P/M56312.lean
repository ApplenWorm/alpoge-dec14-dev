import P.M88889
import P.M31325
import P.M42387
import P.M85374

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554 w439130.w208215.w700302 w439130.w208215.w476770 w439130.w208215.w260169 w439130.w208215.w265044 w439130.w208215.v855993

theorem w696963 : v941921 := by
  intro K F _ _ _ _ _ _ D a la h2
  show w386538 D → v232698 D a la → v501792 D a la
  intro hW hs G μ κ π w253539 w223984 hG hμ hμ1 hsi w673217 hκ hy0 hy1 w721173
  have hπ : π ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hκ
    nlinarith [norm_nonneg (2 * κ), sq_nonneg μ]
  have hD : D (a 1) ≠ 0 := by
    have := hs.w333840.w727026 1 3 (by decide)
    intro h; apply this
    rw [v132842, hs.one, Derivation.map_one_eq_zero, h]; ring
  have w846707 : a 1 ≠ 0 := hs.w333840.ne 1
  let Y : (F → F) → F := fun δ => (algebraMap K F κ * w263372.m768693 D δ a 3 / algebraMap K F la - w253539) / algebraMap K F π
  let Y' : (F → F) → F := fun δ =>
    (-(algebraMap K F κ * w263372.m768693 D δ a 1) / (a 1 * algebraMap K F la) - w223984) / algebraMap K F π
  let base : Set F := {1, a 1, w253539, w223984} ∪ Set.range a ∪ Set.range (fun w842588 : Fin 4 × Fin 4 => w837989 D a la w842588.1 w842588.2) ∪
    Prod.snd '' G
  let w982453 : (F → F) → Set F := fun δ => {a 1, (a 1)⁻¹, algebraMap K F (8 * κ / π), Y δ, Y' δ, Y δ / 1 ^ 3,
    Y' δ / 1 ^ 3, Y δ / a 1 ^ 3, Y' δ / a 1 ^ 3} ∪ Set.range a ∪
    Set.range (fun w842588 : Fin 4 × Fin 4 => w837989 D a la w842588.1 w842588.2) ∪ Prod.snd '' G ∪ (fun s : ℕ × F => s.2 / a 1 ^ s.1) '' G
  have hbf : base.Finite :=
    (((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_range _)).union (hG.image _)
  have htf : ∀ δ, (w982453 δ).Finite := fun δ =>
    ((((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_range _)).union (hG.image _)).union (hG.image _)
  obtain ⟨C, ⟨core⟩, w621878, hcov, hlast⟩ := hW base w982453 hbf htf
  have hN : ∀ x, v468383 K (C.S x).w579066 := fun x => (w621878 x).2
  have hc : ∀ x, w559789.w505239 (C.S x) ∅ := fun x => (w621878 x).1
  have h1 : (1 : F) ∈ base := by simp [base]
  have w350689 : a 1 ∈ base := by simp [base]
  have hab : ∀ i, a i ∈ base := fun i => by simp [base]
  have hpb : ∀ i j, w837989 D a la i j ∈ base := fun i j => Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have hyb : w253539 ∈ base ∧ w223984 ∈ base := ⟨by simp [base], by simp [base]⟩
  have w075897 : ∀ s ∈ G, s.2 ∈ base := fun s hs => Or.inr ⟨s, hs, rfl⟩
  have w421401 : ∀ δ, a 1 ∈ w982453 δ ∧ (a 1)⁻¹ ∈ w982453 δ := fun δ => ⟨by simp [w982453], by simp [w982453]⟩
  have hcov' : ∀ w ∈ v878938 K (a 1), ∃ x, (C.S x).w579066.IsEquiv w := fun w hw =>
    hcov (a 1) w350689 1 h1 w (by rwa [div_one])
  obtain ⟨x0, hx0⟩ := w693345 C core hN h1 w350689 (fun δ => (w421401 δ).1) hD
  obtain ⟨θ, hθ, hF, hF'⟩ : ∃ θ < 0, w889322 C Y (a 1) 3 θ ∧ w889322 C Y' (a 1) 3 θ :=
    w937924.w815824 C core hN hs h2 hμ hκ hπ hy0 hy1 h1 hab hpb hyb fun δ =>
      ⟨(w421401 δ).1, (w421401 δ).2, by simp [w982453], fun i => Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))),
        fun i j => Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩)), by simp [w982453, Y], by simp [w982453, Y']⟩
  have w947021 : ∀ z : C.V, ¬ w934633 C (a 1) z → w553964 ((C.S z).w579066 (a 1)) = 0 → ∀ d, w875373 ((C.S z).w d (a 1)) = 0 :=
    fun z hz h0 d => by rw [flat (C.S z) w846707 (fun ⟨p, q⟩ => hz (w324983 _ (hN z) p q)) h0 d, w291038]
  have hsG : ∀ x, w934633 C (a 1) x → (C.S x).w579066 (a 1 ^ 7 * Y (C.S x).δ0 + Y' (C.S x).δ0) ≤ 1 := by
    intro x hx
    have L := w714118.v761359 (C.S x) hx hs h2 hμ hμ1 hsi w673217 hκ hπ w253539 w223984
    have hs1 : (C.S x).w579066 ((algebraMap K F κ * w221971 a ^ 2 * w837989 D a la 0 2 / 2 - a 1 ^ 7 * w253539 - w223984) /
        algebraMap K F π) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hπ)))]
      exact w721173 _ hx π le_rfl
    rw [show a 1 ^ 7 * Y (C.S x).δ0 + Y' (C.S x).δ0 =
      (algebraMap K F κ * w221971 a ^ 2 * w837989 D a la 0 2 / 2 - a 1 ^ 7 * w253539 - w223984) / algebraMap K F π -
      ((algebraMap K F κ * w221971 a ^ 2 * w837989 D a la 0 2 / 2 - a 1 ^ 7 * w253539 - w223984) / algebraMap K F π -
        a 1 ^ 7 * Y (C.S x).δ0 - Y' (C.S x).δ0) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hs1 L.le)
  have hb := w241721 hF hF' hθ w846707 w350689 w947021 hx0 hsG
  refine ⟨v761929 hc hcov' ⟨x0, hx0⟩, w117456 core hN hc hcov' ⟨x0, hx0⟩ G hD h1 w350689 w075897
    (fun δ => ⟨(w421401 δ).1, (w421401 δ).2, fun s hs => ⟨Or.inl (Or.inr ⟨s, hs, rfl⟩), Or.inr ⟨s, hs, rfl⟩⟩⟩) hlast,
    fun x => Y (C.S x.1).δ0, fun x => Y' (C.S x.1).δ0,
    w321859 hN hc hcov' ⟨x0, hx0⟩ hF hθ w846707 w350689 (fun δ => by simp [w982453]) (fun δ => by simp [w982453])
      (fun z => (hb z).1) hlast,
    w321859 hN hc hcov' ⟨x0, hx0⟩ hF' hθ w846707 w350689 (fun δ => by simp [w982453]) (fun δ => by simp [w982453])
      (fun z => (hb z).2) hlast,
    fun x => w714118.v761359 (C.S x.1) x.2 hs h2 hμ hμ1 hsi w673217 hκ hπ w253539 w223984⟩

end w439130.w208215

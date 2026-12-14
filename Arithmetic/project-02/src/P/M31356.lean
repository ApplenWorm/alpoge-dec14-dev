import P.M90629

noncomputable section

open MvPolynomial w439130.V.w052580 NumberField
open scoped ENNReal

namespace w439130.w633140

variable {L K : Type} [Field L] [Field K] [Algebra L K]

section Transport
variable {K' : Type} [Field K'] [Algebra L K'] (e : K' ≃ₐ[L] K)

theorem w561641.v663963 {X : v827334 L K} {Y : v827334 L K'} (h : ∀ b, ∃ c, ∀ a, a ∈ Y.w667821 c ↔ e a ∈ X.w667821 b)
    {O : ValuationSubring K} (hO : w561641 X O) : w561641 Y (O.comap (e : K' →+* K)) := by
  obtain ⟨w713276, b, q, hq⟩ := hO
  obtain ⟨c, hc⟩ := h b
  let φ : Y.w667821 c →+* X.w667821 b :=
    ((e : K' →+* K).comp (Y.w667821 c).val.toRingHom).codRestrict (X.w667821 b) fun a => (hc a).1 a.2
  refine ⟨fun ht => w713276 (eq_top_iff.2 fun a _ => ?_), c, PrimeSpectrum.comap φ q, Set.ext fun w => ?_⟩
  · have : e.symm a ∈ O.comap (e : K' →+* K) := ht ▸ trivial
    simpa [ValuationSubring.mem_comap] using this
  · change e w ∈ (O : Set K) ↔ _
    rw [hq]
    constructor
    · rintro ⟨s, hs, hw⟩
      refine ⟨⟨e.symm s, (hc _).2 (by simp)⟩, fun hm => hs ?_, (hc _).2 (by simpa using hw)⟩
      have hφ : φ ⟨e.symm s, (hc _).2 (by simp)⟩ = s := Subtype.ext (e.apply_symm_apply s)
      exact hφ ▸ hm
    · rintro ⟨s, hs, hw⟩
      exact ⟨φ s, hs, by have := (hc _).1 hw; rwa [map_mul] at this⟩

def v412612 (X : v827334 L K) : v827334 L K' where
  M := X.M
  x i := e.symm (X.x i)
  x_zero := by rw [X.x_zero, map_one]
  x_ne b := (map_ne_zero _).2 (X.x_ne b)
  w501751 := by
    have h := IntermediateField.adjoin_map L (Set.range X.x) (e.symm : K →ₐ[L] K')
    rw [X.w501751, ← Set.range_comp] at h
    exact eq_top_iff.2 fun a _ => h ▸ ⟨e a, trivial, e.symm_apply_apply a⟩

theorem w971709 (X : v827334 L K) (b : Fin (X.M + 1)) (a : K') :
    a ∈ (v412612 e X).w667821 b ↔ e a ∈ X.w667821 b := by
  have h : (v412612 e X).w667821 b = (X.w667821 b).map (e.symm : K →ₐ[L] K') := by
    have h₁ : (fun i => e.symm (X.x i) / e.symm (X.x b)) = (e.symm : K →ₐ[L] K') ∘ fun i => X.x i / X.x b :=
      funext fun i => (map_div₀ e.symm _ _).symm
    change Algebra.adjoin L (Set.range fun i => e.symm (X.x i) / e.symm (X.x b)) = (Algebra.adjoin L _).map _
    rw [AlgHom.map_adjoin, h₁, Set.range_comp]
  rw [h, Subalgebra.mem_map]
  exact ⟨fun ⟨c, hc, hca⟩ => by simpa [← hca] using hc, fun ha => ⟨e a, ha, e.symm_apply_apply a⟩⟩

theorem w561641.v412612 {X : v827334 L K} {O : ValuationSubring K} (hO : w561641 X O) :
    w561641 (v412612 e X) (O.comap (e : K' →+* K)) :=
  hO.v663963 (Y := w633140.v412612 e X) e fun b => ⟨b, w971709 e X b⟩

end Transport

section w112121
variable [CharZero L] {E : IntermediateField L K} (e : E ≃ₐ[L] K) (he : ∀ a, e a = a)
include he

theorem w996037 (differentials : v329938) (chain : v887503) {n m : ℕ} {τ : Fin n → E} {g : E}
    (hτ : IsTranscendenceBasis L τ) {W : ValuationSubring E} (h : w818004 L n m
      (W.comap (e.symm : K →+* E) : Set K) (v440608 L m (fun i => (τ i : K)) (g : K))) :
    w818004 L n m (W : Set E) (v440608 L m τ g) := by
  obtain ⟨w637352, -, w000881⟩ := differentials L K n
  obtain ⟨D, hD⟩ := w637352 (fun i => (τ i : K)) (hτ.1.map' (f := E.val) Subtype.val_injective)
  obtain ⟨ev, w000881⟩ := w000881 m D
  have w313712 : v015178 D (fun i => (τ i : K)) = 1 := by
    rw [v015178, show (Matrix.of fun a i => D a (τ i)) = 1 from Matrix.ext fun a i => by simp [hD, Matrix.one_apply],
      Matrix.det_one]
  obtain ⟨t, c, y, hc, hy, hsum⟩ := h
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  choose j hj hj' using fun s r => chain L K E n τ (fun l => e.symm (y s r l)) hτ
  have hj₁ : ∀ s r, v015178 D (y s r) = j s r := fun s r => by simpa only [hs, w313712, mul_one] using hj' s r D
  have w107972 := congrArg ev hsum
  simp only [v440608, map_smul, map_sum, w000881, w313712, hj₁, smul_eq_mul, Finset.prod_const_one, mul_one] at w107972
  have w639332 : g = ∑ s, e.symm (c s) * ∏ r, j s r := e.injective (by simpa [he, hs] using w107972)
  refine ⟨t, fun s => e.symm (c s), fun s r l => e.symm (y s r l), hc, hy, ?_⟩
  simp only [v440608, smul_smul, hj, MultilinearMap.map_smul_univ, w639332, Finset.sum_smul]

theorem w926916 (differentials : v329938) (chain : v887503) {X : v827334 L K}
    {μ : ValuationSubring K → ℝ≥0∞} {n m : ℕ} {τ : Fin n → E} {g : E} (hτ : IsTranscendenceBasis L τ)
    (h : w014810 X μ (v440608 L m (fun i => (τ i : K)) (g : K))) :
    w014810 (v412612 e X) (w260606 X μ E) (v440608 L m τ g) := by
  intro W hW
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  obtain ⟨u, a, hu, hle, hreg⟩ := h _ (hW.v663963 e.symm fun b => ⟨b, fun a => by
    rw [w971709 e X b, e.apply_symm_apply]⟩)
  refine ⟨e.symm u, a, ⟨(map_ne_zero _).2 hu.1, fun w => ?_⟩, le_trans ?_ hle, ?_⟩
  · have := hu.2 (e w)
    rw [w108203, w637928] at this
    simpa using this
  · refine add_le_add le_rfl (ENNReal.div_le_div_left (le_iInf fun O => le_iInf fun r => le_iInf fun h => ?_) _)
    obtain rfl : W.comap (e.symm : K →+* E) = O := by
      ext w
      rw [← h.2.1]
      change (e.symm w : K) ∈ O ↔ _
      rw [hs]
    exact le_mul_of_one_le_left' (by exact_mod_cast h.2.v585129)
  · rw [v440608, smul_smul] at hreg ⊢
    refine w996037 e he differentials chain hτ ?_
    rwa [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hs]

omit [CharZero L] in
theorem w565296 (X : v827334 L K) : w640457 X (v412612 e X) := fun O hO => Or.inr <| by
  have h : algebraMap E K = (e : E →+* K) := RingHom.ext fun a => (he a).symm
  rw [h]
  exact hO.v412612 e

omit [CharZero L] in
theorem w403504.w248980 {X : v827334 L K} {G : MvPolynomial (Fin (X.M + 1)) L} {F : Type} [Field F] [Algebra F L]
    {P : Set (Fin (X.M + 1) → F)} (h : w403504 X (v412612 e X) G P) : w558216 G P := by
  refine Set.Finite.subset h fun Q hQ => ?_
  obtain ⟨y, hy, c, hc⟩ := hQ.2
  refine ⟨hQ.1, y, hy, 1, fun i : Fin (X.M + 1) => C c * .X i, algebraMap L K c, fun i : Fin (X.M + 1) =>
    ⟨(isHomogeneous_X L i).C_mul c, ?_, ?_⟩⟩
  · rw [map_mul, aeval_C, aeval_X, ← he]
    exact congrArg _ (e.apply_symm_apply _).symm
  · rw [map_mul, aeval_C, aeval_X]
    exact (congrFun hc i).symm

end w112121

theorem w710226 (differentials : v329938) (chain : v887503) (w631139 : w984868)
    (w361512 : w953299) (finite : w147506) (rings : w762615) : w601879 := by
  intro L K _ _ _ _ X Δ n hn hΔ ⟨m, ω, hω, hreg⟩
  obtain ⟨E, e, he⟩ : ∃ (E : IntermediateField L K) (e : E ≃ₐ[L] K), ∀ a, e a = a :=
    ⟨⊤, IntermediateField.topEquiv, fun _ => rfl⟩
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  obtain ⟨τ, hτ⟩ := hΔ.1
  choose f hf using fun i => ((differentials L K n).2.1 τ hτ).2 m (ω i)
  have hτ' : IsTranscendenceBasis L fun i => e.symm (τ i) := e.symm.isTranscendenceBasis hτ
  have w103511 : w981548 Δ n m (fun i => (e.symm (τ i) : K)) fun i => (e.symm (f i) : K) :=
    ⟨hn, by simpa only [hs, ← hf] using hω, fun i b q hq => (hΔ.2.2.2 b q hq).imp fun z => Exists.imp fun ι hz =>
      ⟨hz, w631139 L K X Δ n n m E _ _ _ b q z ι hΔ (w565296 e he X) hτ'
        (w926916 e he differentials chain hτ' (by simpa only [hs, ← hf] using hreg i)) hq hz⟩⟩
  obtain ⟨G, g, hG, w937673, hfin⟩ := finite L K X Δ n m E (v412612 e X) _ _ hΔ.2.1 ⟨_, hτ'⟩
    ((w361512 L K X Δ n n m _ _ hΔ).1 w103511)
  refine ⟨G, g, hG, fun h0 => w937673 ?_, fun F _ _ _ S => ?_, fun F _ _ _ T hF => (hfin F T hF).w248980 e he⟩
  · exact (comp_aeval_apply X.x (e.symm : K →ₐ[L] E) G).symm.trans
      ((congrArg (e.symm : K →ₐ[L] E) h0).trans (map_zero _))
  · obtain ⟨T, -, hT⟩ := rings F S
    exact ((hfin F T (w559193 F)).w248980 e he).subset fun Q hQ =>
      ⟨hQ.1, hQ.2.imp fun y hy => ⟨hT L K X Δ y hy.1, hy.2⟩⟩

end w439130.w633140

module
public import P.M52908
public import P.M16074
public import P.M01265
public import P.M49769
public import P.M12049
public import P.M98836
public import P.M26374
public import P.M32419
public import P.M02033

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w993584.w982150
open w357961 w357961.w080701 w883580.Field

theorem w665673 {Γ Δ : Type} {Y : w131897 → Δ} {Z : w131897 → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) :
    w704569 Y Z := by
  intro ω ω' hz
  rw [h, h, hz]

theorem w160262 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {X : w131897 → A} {Y : w131897 → B} {Z : w131897 → C}
    (h : w369767 (v908891 (v908891 X Y) Z)) : w369767 (v908891 (v908891 X Z) Y) :=
  w063112.w523873 h
    ((Equiv.prodAssoc A B C).trans
      ((Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm B C)).trans (Equiv.prodAssoc A C B).symm))

end w883580.Field.v690086.w993584.w982150

namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580.Field
open w883580.Field.v690086.w993584.w984843 w883580.Field.v690086.w993584.w982150

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w994063 (hH : w416668 L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.w668408 N), (∀ α, K.v886155 (N α)) →
    ∀ w046264 : ∀ α, w131897 → w778835 w.D (N α), w369767 (fun o α => w046264 α o) →
    ∀ {Δ : Type} (W : w131897 → Δ), Loc W →
      Indep (w487558 p (w046264 α₀)) (fun o => (W o, fun α : {α // α ≠ α₀} => w046264 α o)) →
    ∃ L₀ : w131897 → w778835 w.D (N α₀), w369767 L₀ ∧ w487558 p L₀ = w487558 p (w046264 α₀) ∧
      Indep L₀ (fun o => (W o, fun α : {α // α ≠ α₀} => w046264 α o)) ∧
      dist (w.w420401 p (K.U.w978769 N hN (Function.update w046264 α₀ L₀))) (w.w420401 p (K.U.w978769 N hN w046264)) ≤
        6 * (4 * sc.T ^ (-9 : ℤ)) := by
  obtain ⟨cm, w672386⟩ := w950838 hH
  refine ⟨max cm 1, fun c hc cF w sc g w465045 σ p κ _ _ K α₀ N _ hN w910240 w046264 w068228 Δ W hW hE => ?_⟩
  have mv := w672386 c (le_trans (le_max_left _ _) hc) cF w sc g w465045 σ p κ K α₀
  have hY : 1 ≤ sc.Y := by linarith [sc.w581903]
  obtain ⟨N₁, ρ, hsN, w882606, w054901, w032021, w646646, w185418, w463522, w395351, w244292, w307375, w333589, w254542, w462922, w629762, hls, w567376⟩ :=
    w094482 K (le_trans (le_max_right _ _) hc) (w910240 α₀) hY
  haveI : NeZero N₁ := ⟨w395351.1⟩
  haveI : NeZero ρ := ⟨w244292.1⟩
  haveI : NeZero (N α₀ / K.Γ ^ 2) := ⟨w307375.1⟩
  haveI : NeZero (N₁ / K.Γ ^ 2) := ⟨Nat.pos_iff_ne_zero.1 w185418⟩
  haveI w990699 : ∀ α, NeZero (Function.update N α₀ N₁ α) := w076951 N α₀ N₁
  have hS0 : ∀ α, K.w677233 (N α) := fun α => K.w288898 (w910240 α)
  have hS1 : ∀ α, K.w677233 (Function.update N α₀ N₁ α) := by
    intro α
    by_cases h : α = α₀
    · subst h; rw [Function.update_self]; exact w395351
    · rw [Function.update_of_ne h]; exact hS0 α
  have hA1 : K.U.w668408 (Function.update N α₀ N₁) := K.w858108 hS1
  have hoff : ∀ α, α ≠ α₀ → N α = Function.update N α₀ N₁ α := fun α h => (Function.update_of_ne h _ _).symm
  have hsplit := w263571 α₀ w068228
  obtain ⟨w161208, hOu, w820497⟩ := w250976.1 hsplit
  obtain ⟨R₁, w147243, w288812⟩ := w264918 (w778835 w.D (N₁ / K.Γ ^ 2)) w068228.1
  have w262453 : Indep R₁ (v908891 (w046264 α₀) (v926624 w046264 α₀)) :=
    w288812.mono (w063112.w656511 _) (w665673 (fun t => (t α₀, fun α : {α // α ≠ α₀} => t α))
      fun _ => rfl)
  have hasc := w262453.v084743 w820497
  have w733696 : Indep (w046264 α₀) R₁ :=
    (w262453.mono (w063112.w656511 _) (w063112.w918754 _ _)).symm
  have w207405 : Indep (v908891 (w046264 α₀) R₁) (v926624 w046264 α₀) :=
    hasc.1.mono (w665673 (fun t => (t.2, t.1)) fun _ => rfl) (w063112.w656511 _)
  set X₁ : w131897 → w778835 w.D N₁ := fun ω => w888436 (K.Γ ^ 2) (N₁ := N₁) (w046264 α₀ ω) (R₁ ω) with hX₁
  set w430761 : w131897 → w778835 w.D (N α₀ / K.Γ ^ 2) := fun ω => w839420 (K.Γ ^ 2) (N₁ := N₁) (w046264 α₀ ω) (R₁ ω) with w509380
  obtain ⟨w559711, w814019⟩ := w345561 hsN w882606 w161208 w147243 w733696 w207405
  set T1 := w393779 w046264 α₀ X₁ with w857782
  have w931696 : w369767 fun o => ((fun α => T1 α o), w430761 o) :=
    w022944 w046264 α₀ (w250976.2 ⟨w559711, hOu, w814019⟩)
  have w867660 : p.1.ι (σ • (((K.Γ ^ 2 : ℕ) : 𝓞 L))) = 0 := by
    obtain ⟨k, hk⟩ := K.w329261
    have w578897 : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have h0 : p.1.ι (((p.1.P : ℕ) : 𝓞 L)) = 0 := RingHom.mem_ker.1 (w575112 p.1.ι)
    have hP0 : (p.1.P : ℕ) ≠ 0 := p.1.P.2.ne_zero
    rw [K.frob, hk]
    simp only [w147085]
    rw [← pow_mul, Nat.cast_pow, map_pow, h0]
    simp [w578897, hP0]
  have w975281 : v780494 (fun o => w.w623945 1 (w046264 α₀) o ≠ w.w623945 1 (T1 α₀) o + ((K.Γ ^ 2 : ℕ) : 𝓞 L) * w.w623945 1 w430761 o) ≤
      sc.τ / 4 := by
    have e := w577335 (w.v072991 1) w046264 α₀ X₁
    have hp := w526874 (w.v072991 1) hsN w882606 w161208 w147243 w733696
    refine le_trans (le_of_eq ?_) (hp.trans w462922)
    congr 1
    funext o
    rw [show w.w623945 1 (T1 α₀) o = w136914 (w.v072991 1) (X₁ o) from congrFun e o]
  have dA := mv (Function.update N α₀ N₁) N hA1 hN hS1 hS0 hoff T1 w046264
    (fun α h => (w800893 w046264 α₀ X₁ h).symm) (N α₀ / K.Γ ^ 2) w430761 w307375 (by rw [Function.update_self]; exact w333589)
    w931696 w068228 _ w867660 hls w975281
  obtain ⟨π, w113218, w301980, w957837⟩ := w274099 w.tov166225 w.w949725.short w.w949725.w768198 w.w949725.w243462 p
    (by simpa [w147085] using K.w927916)
  have hπ' : Ideal.span {π, ((K.Γ ^ 2 : ℕ) : 𝓞 L)} = RingHom.ker p.1.ι := by
    obtain ⟨k, hk⟩ := K.w329261
    have w578897 : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have := w957837 (k * 2) (by omega)
    rw [hk, ← pow_mul, Nat.cast_pow]
    exact this
  have w441070 : Loc (v908891 W (v908891 (fun o α => w046264 α o) R₁)) := hW.v908891 (w068228.1.v908891 w147243.1)
  obtain ⟨w199456, w245609, w823290⟩ := w264918 (w778835 w.D ρ × w778835 w.D (N α₀ / K.Γ ^ 2)) w441070
  set R : w131897 → w778835 w.D ρ := fun ω => (w199456 ω).1 with hR
  set Z' : w131897 → w778835 w.D (N α₀ / K.Γ ^ 2) := fun ω => (w199456 ω).2 with hZ'
  have w339939 : w369767 (v908891 R Z') := w245609
  obtain ⟨w286941, w562964, w696146⟩ := w250976.1 w339939
  have w030282 : Indep R (v908891 W (v908891 (fun o α => w046264 α o) R₁)) :=
    w823290.mono (w665673 (fun t => t.1) fun _ => rfl) (w063112.w656511 _)
  have w151504 : Indep (v908891 (v908891 W (v908891 (fun o α => w046264 α o) R₁)) R) Z' :=
    ((show Indep (v908891 W (v908891 (fun o α => w046264 α o) R₁)) (v908891 R Z') from w823290.symm).v084743 w696146).1
  set X₂ : w131897 → w778835 w.D N₁ := fun ω => w251105 (w.v072991 1) (X₁ ω) (π * w136914 (w.v072991 1) (R ω)) with hX₂
  have w327713 : Indep X₁ (v926624 w046264 α₀) := w814019.mono (w063112.w918754 _ _) (w063112.w656511 _)
  have w659561 : w369767 (v908891 X₁ (v926624 w046264 α₀)) := w250976.2 ⟨w063112.w812984 w559711, hOu, w327713⟩
  have hQR : Indep (v908891 X₁ (v926624 w046264 α₀)) R :=
    (w030282.mono (w063112.w656511 _)
      (w665673 (fun b => (w888436 (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2,
        fun α : {α // α ≠ α₀} => b.2.1 α)) fun _ => rfl)).symm
  have w834797 : w369767 (v908891 X₂ (v926624 w046264 α₀)) :=
    (Indep.w381272 w659561 hQR fun r => Equiv.prodCongr
      (Equiv.addRight (w909024 (w.v072991 1) N₁ (π * w136914 (w.v072991 1) r))) (Equiv.refl _)).1
  have w645648 : w369767 fun o => ((fun α => T1 α o), R o) :=
    w022944 w046264 α₀ (w160262 (w250976.2 ⟨w659561, w286941, hQR⟩))
  set w074002 := w393779 w046264 α₀ X₂ with w944431
  have w505168 : w369767 fun o α => w074002 α o := w338005 w046264 α₀ w834797
  have w953960 : p.1.ι (σ • π) = 0 := by
    rw [K.frob, RingHom.mem_ker.1 w113218]
    exact zero_pow p.1.P.2.ne_zero
  have w272684 : Real.log (1 + NumberField.house (π : L)) ≤ sc.T ^ 2 := by
    refine le_trans (Real.log_le_log (by linarith [NumberField.house_nonneg (π : L)]) ?_) w567376
    have : NumberField.house (π : L) ≤ w.w809109 * (w147085 p : ℕ) := by simpa [w147085] using w301980
    linarith
  have w916902 : 0 ≤ w.w809109 := by linarith [w.w949725.hundred]
  have hB : ∀ ω j, |(((w.v072991 1).repr (π * w136914 (w.v072991 1) (R ω)) j : ℤ) : ℝ)| ≤
      w.w809109 * ((w.w809109 * (w147085 p : ℕ)) * (w.w809109 * Fintype.card w.D * ρ)) := by
    intro ω j
    have h1 := (w.w949725.house 1 (π * w136914 (w.v072991 1) (R ω))).1 j
    have h2 : NumberField.house (((π * w136914 (w.v072991 1) (R ω) : 𝓞 L)) : L) ≤
        NumberField.house (π : L) * NumberField.house ((w136914 (w.v072991 1) (R ω) : 𝓞 L) : L) := by
      push_cast
      exact NumberField.house_mul_le _ _
    have h3 := w178017.w155936 w 1 (R ω)
    have w635700 : NumberField.house (π : L) ≤ w.w809109 * (w147085 p : ℕ) := by simpa [w147085] using w301980
    have h4 : NumberField.house (π : L) * NumberField.house ((w136914 (w.v072991 1) (R ω) : 𝓞 L) : L) ≤
        (w.w809109 * (w147085 p : ℕ)) * (w.w809109 * Fintype.card w.D * ρ) :=
      mul_le_mul w635700 h3 (NumberField.house_nonneg _) (by positivity)
    calc _ ≤ w.w809109 * NumberField.house (((π * w136914 (w.v072991 1) (R ω) : 𝓞 L)) : L) := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h4) w916902
  have w858451 : Indep X₁ fun ω => π * w136914 (w.v072991 1) (R ω) :=
    w030282.symm.mono (w665673 (fun b => w888436 (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2) fun _ => rfl)
      (w665673 (fun r => π * w136914 (w.v072991 1) r) fun _ => rfl)
  have w651522 : v780494 (fun o => w.w623945 1 (w074002 α₀) o ≠ w.w623945 1 (T1 α₀) o + π * w.w623945 1 R o) ≤ sc.τ / 4 := by
    have e1 := w577335 (w.v072991 1) w046264 α₀ X₁
    have e2 := w577335 (w.v072991 1) w046264 α₀ X₂
    have hp := w984843.w155340 (w.v072991 1) (w063112.w812984 w559711) w858451 hB
    refine le_trans (le_of_eq ?_) (hp.trans w629762)
    congr 1
    funext o
    rw [show w.w623945 1 (T1 α₀) o = w136914 (w.v072991 1) (X₁ o) from congrFun e1 o,
      show w.w623945 1 (w074002 α₀) o = w136914 (w.v072991 1) (X₂ o) from congrFun e2 o]
  have w187344 := mv (Function.update N α₀ N₁) (Function.update N α₀ N₁) hA1 hA1 hS1 hS1 (fun α _ => rfl) T1 w074002
    (fun α h => (w800893 w046264 α₀ X₂ h).trans (w800893 w046264 α₀ X₁ h).symm) ρ R w244292
    (by rw [Function.update_self]; exact w254542) w645648 w505168 π w953960 w272684 w651522
  have hNM : N α₀ = K.Γ ^ 2 * (N α₀ / K.Γ ^ 2) := (Nat.mul_div_cancel' hsN).symm
  have hX : ∀ ω j, (((X₁ ω j).val : ℕ) : ZMod (K.Γ ^ 2)) = (((w046264 α₀ ω j).val : ℕ) : ZMod (K.Γ ^ 2)) :=
    fun ω j => (ZMod.natCast_eq_natCast_iff' _ _ _).2 (w683847 hsN w882606 _ _ j)
  set L₀ : w131897 → w778835 w.D (N α₀) := fun ω => w606716 (w.v072991 1) π (K.Γ ^ 2) (N α₀) (X₁ ω) (R ω) (Z' ω) with w706792
  have hi : Indep (fun ω => (R ω, Z' ω))
      (fun ω => ((W ω, fun α : {α // α ≠ α₀} => w046264 α ω), w046264 α₀ ω, X₁ ω)) :=
    w823290.mono (w665673 (fun t => (t.1, t.2)) fun _ => rfl)
      (w665673 (fun b => ((b.1, fun α : {α // α ≠ α₀} => b.2.1 α), b.2.1 α₀,
        w888436 (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2)) fun _ => rfl)
  obtain ⟨w537266, w119644⟩ := w390278 p.1.ι (w.v072991 1) hπ' hNM w882606 w054901 w161208 hX w339939 hE.2.1 hi hE
  have w923764 : w369767 (v908891 L₀ (v926624 w046264 α₀)) :=
    w250976.2 ⟨w537266, hOu, w119644.mono (w063112.w656511 _) (w063112.w240671 W _)⟩
  have w015004 := w571633 w046264 α₀ w923764
  have w232320 : Indep (v908891 X₂ (v926624 w046264 α₀)) Z' :=
    w151504.mono (w665673 (fun v => (w251105 (w.v072991 1) (w888436 (K.Γ ^ 2) (N₁ := N₁) (v.1.2.1 α₀) v.1.2.2)
      (π * w136914 (w.v072991 1) v.2), fun α : {α // α ≠ α₀} => v.1.2.1 α)) fun _ => rfl) (w063112.w656511 _)
  have w919821 : w369767 fun o => ((fun α => w074002 α o), Z' o) :=
    w022944 w046264 α₀ (w160262 (w250976.2 ⟨w834797, w562964, w232320⟩))
  have w116273 : Indep Z' fun ω => (X₁ ω, R ω) :=
    (w151504.mono (w665673 (fun v => (w888436 (K.Γ ^ 2) (N₁ := N₁) (v.1.2.1 α₀) v.1.2.2, v.2)) fun _ => rfl)
      (w063112.w656511 _)).symm
  have w578895 : v780494 (fun o => w.w623945 1 (Function.update w046264 α₀ L₀ α₀) o ≠
      w.w623945 1 (w074002 α₀) o + ((K.Γ ^ 2 : ℕ) : 𝓞 L) * w.w623945 1 Z' o) ≤ sc.τ / 4 := by
    have e2 := w577335 (w.v072991 1) w046264 α₀ X₂
    have hp := w251794 (w.v072991 1) π hNM w882606 w562964 w116273
    refine le_trans (le_of_eq ?_) (hp.trans w462922)
    congr 1
    funext o
    rw [Function.update_self, show w.w623945 1 (w074002 α₀) o = w136914 (w.v072991 1) (X₂ o) from congrFun e2 o]
  have w849597 := mv (Function.update N α₀ N₁) N hA1 hN hS1 hS0 hoff w074002 (Function.update w046264 α₀ L₀)
    (fun α h => by rw [Function.update_of_ne h]; exact (w800893 w046264 α₀ X₂ h).symm) (N α₀ / K.Γ ^ 2) Z' w307375
    (by rw [Function.update_self]; exact w333589) w919821 w015004 _ w867660 hls w578895
  refine ⟨L₀, w537266, ?_, w119644, ?_⟩
  · funext o
    exact w271133 p.1.ι (w.v072991 1) hπ' hNM w882606 (hX o) (R o) (Z' o)
  · have t1 := dist_triangle (w.w420401 p (K.U.w978769 N hN (Function.update w046264 α₀ L₀)))
      (w.w420401 p (K.U.w978769 (Function.update N α₀ N₁) hA1 w074002)) (w.w420401 p (K.U.w978769 N hN w046264))
    have t2 := dist_triangle (w.w420401 p (K.U.w978769 (Function.update N α₀ N₁) hA1 w074002))
      (w.w420401 p (K.U.w978769 (Function.update N α₀ N₁) hA1 T1)) (w.w420401 p (K.U.w978769 N hN w046264))
    rw [dist_comm] at dA
    linarith

end w883580.Field.v690086.w993584

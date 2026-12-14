module
public import P.M91504
public import P.M01237
public import P.M04437
public import P.M88676

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w939637
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field
open w357961.w080701.w063112

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w367672 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (c₁ c₀ : w354910 L) (c : ν → w354910 L)
      (X : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : w131897 → w778835 E.w.D (E.P ^ e))
      (H : w131897 → w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ν → w131897 → w778835 E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e →
      E.w323743 m c₁ (E.P ^ e * E.Υ ^ 2) → E.w323743 m c₀ (E.P ^ e) → E.w323743 m c₀ (E.P ^ e * E.Υ ^ 4) →
      (∀ z, E.w323743 m (c z) (E.P ^ e)) →
      E.w328791 m r (E.Z ^ k')⁻¹ c₁ → E.w328791 m r (E.Z ^ k')⁻¹ c₀ → (∀ z, E.w328791 m r (E.Z ^ k')⁻¹ (c z)) →
      E.v886155 m r (E.P ^ e) → E.v886155 m r (E.P ^ e * E.Υ ^ 2) → E.v886155 m r (E.P ^ e * E.Υ ^ 4) →
      w369767 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      dist (E.S.v040221 (E.ℛ.w293067 c₁ _ X ⊞₂ E.ℛ.w293067 c₀ _ Y ⊞₂ E.w158919 c (fun _ => E.P ^ e) T))
        (E.S.v040221 (E.ℛ.w293067 c₁ _ X ⊞₂ E.ℛ.w293067 c₀ _ (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) ⊞₂
          E.w158919 c (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c', hM⟩ := w722392 (L := L) (κ + 1) k
  refine ⟨k', c', fun E hE ν _ _ m r e c₁ c₀ cc X Y H T hν hr w795422 hf1 w029106 w172827 hfc hR1 w221876 w797648 hS0 hS2 w224482 hU => ?_⟩
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have w579870 : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ w795422
  have w780940 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right w579870 _
  have hres : E.v163401 r (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) = E.v163401 r Y := by
    funext o j
    rw [w134786.w516373 E r w780940]
    simp only [w541013.w302592, map_natCast]
    push_cast
    have hz : ((E.P : ZMod (E.P ^ r))) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [ZMod.natCast_zmod_val, hz, zero_mul, add_zero]
  let w548667 : w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × w778835 E.w.D (E.P ^ e) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ν → w778835 E.w.D (E.P ^ e)) →+ w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × w778835 E.w.D (E.P ^ e) × (ν → w778835 E.w.D (E.P ^ e)) :=
    AddMonoidHom.mk' (fun x => (x.1, x.2.1, x.2.2.2)) (fun _ _ => rfl)
  have hfp : Function.Surjective w548667 := by
    rintro ⟨x, y, t⟩
    exact ⟨(x, y, 0, t), rfl⟩
  have w400178 : w369767 (fun o => (X o, Y o, fun z => T z o)) := w369767.comp hU (w904530 w548667 hfp)
  have w513829 : E.w295295 (w302271.w946805 (q := fun _ => E.P ^ e) X Y T) := w302271.w611200 E X Y T w400178
  let w130799 : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × (ν → w778835 E.w.D (E.P ^ e)) := fun ω => (X ω, fun z => T z ω)
  let e₁ : (w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × w778835 E.w.D (E.P ^ e) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ν → w778835 E.w.D (E.P ^ e))) ≃ (w778835 E.w.D (E.P ^ e) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × (ν → w778835 E.w.D (E.P ^ e))) :=
    { toFun := fun x => ((x.2.1, x.2.2.1), (x.1, x.2.2.2)),
      invFun := fun x => (x.2.1, x.1.1, x.1.2, x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h0 : w369767 (v908891 (v908891 Y H) w130799) := w523873 hU e₁
  obtain ⟨w821971, hR, hI⟩ := w250976.1 h0
  have hrp := w605544.w162601 E r w579870 Y H w821971
  have w990265 : w704569 (v908891 (E.v163401 r Y) H) (v908891 Y H) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have h3 : E.v163401 r Y ω = E.v163401 r Y ω' := by
      funext j
      rw [w134786.w662881, w134786.w662881, h1]
    show (E.v163401 r Y ω, H ω) = (E.v163401 r Y ω', H ω')
    rw [h3, h2]
  have h1 : w369767 (v908891 (v908891 (E.v163401 r Y) H) w130799) := w250976.2 ⟨hrp, hR, hI.mono w990265 (w656511 _)⟩
  have h3 := w302271.w489166 E w795422 (E.v163401 r Y) H X T h1
  have hJ' : E.w295295 (w302271.w946805 (q := fun _ => E.P ^ e) X (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) T) :=
    w302271.w611200 E X (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) T h3
  have w604799 : ∀ i, E.w323743 m (w302271.w975834 c₁ c₀ cc i)
      (w302271.w814766 (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, w029106, hfc z]
  have w168814 : ∀ i, E.w323743 m (w302271.w975834 c₁ c₀ cc i)
      (w302271.w814766 (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, w172827, hfc z]
  have w561876 : ∀ i, E.w328791 m r (E.Z ^ k')⁻¹ (w302271.w975834 c₁ c₀ cc i) := by
    intro i; rcases i with _ | _ | z
    exacts [hR1, w221876, w797648 z]
  have w910240 : ∀ i, E.v886155 m r (w302271.w814766 (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, hS0, hS0]
  have w741999 : ∀ i, E.v886155 m r
      (w302271.w814766 (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, w224482, hS0]
  have hpr : ∀ i, v780494 (fun o => E.v163401 r (w302271.w946805 (q := fun _ => E.P ^ e) X Y T i) o ≠
      E.v163401 r (w302271.w946805 (q := fun _ => E.P ^ e) X (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) T i) o) ≤
      E.sc.τ / 8 := by
    intro i
    have h0 : v780494 (fun o => E.v163401 r (w302271.w946805 (q := fun _ => E.P ^ e) X Y T i) o ≠
        E.v163401 r (w302271.w946805 (q := fun _ => E.P ^ e) X (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) T i) o) = 0 := by
      rcases i with _ | _ | z
      · show v780494 (fun o => E.v163401 r X o ≠ E.v163401 r X o) = 0
        simp [v780494]
      · show v780494 (fun o => E.v163401 r Y o ≠ E.v163401 r (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) o) = 0
        rw [hres]
        simp [v780494]
      · show v780494 (fun o => E.v163401 r (T z) o ≠ E.v163401 r (T z) o) = 0
        simp [v780494]
    rw [h0]
    have := E.sc.w282656
    linarith
  have key := hM E hE m r (w302271.w975834 c₁ c₀ cc)
    (w302271.w814766 (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e))
    (w302271.w814766 (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e))
    (w302271.w946805 (q := fun _ => E.P ^ e) X Y T)
    (w302271.w946805 (q := fun _ => E.P ^ e) X (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) T)
    (w302271.v728609 E hν) w604799 w168814 w561876 w910240 w741999 w513829 hJ' hpr
  rw [w302271.w998972 E m c₁ c₀ cc _ _ _ X Y T w604799 w513829,
    w302271.w998972 E m c₁ c₀ cc _ _ _ X (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) T w168814 hJ']
  exact key

end w920300.w541013.w939637

end

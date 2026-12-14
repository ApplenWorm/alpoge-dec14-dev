module
public import P.M63944
public import P.M34009
public import P.M41251
public import P.M74792
public import P.M59972

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w696642
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w187882 (w : w178017 L) {κ ν : Type} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]
    (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (pos : κ → ν) {ω : ℕ} [NeZero ω] (W : κ → w131897 → w778835 w.D ω) {s : ℕ}
    (α : κ) (hs : s ∣ w340002 (pos α)) (w827117 : s ∣ ω) (o : w131897) (j : w.D) :
    (w993869 w X pos W α o j).val % s =
      (ZMod.castHom w827117 (ZMod s) ((((X (pos α) o j).val : ℕ) : ZMod ω) - W α o j)).val := by
  have e1 : w993869 w X pos W α o j = X (pos α) o j - ((((W α o j).val : ℕ)) : ZMod (w340002 (pos α))) := by
    simp [w993869, w251105, w909024, w577046, sub_eq_add_neg]
  have key : ∀ {Q : ℕ} [NeZero Q] (h : s ∣ Q) (y : ZMod Q), y.val % s = (ZMod.castHom h (ZMod s) y).val := by
    intro Q _ h y
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [e1, key hs]
  congr 1
  simp only [map_sub, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val]

theorem w560447 (w : w178017 L) {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)] (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (pos w785716 : κ → ν)
    (hpos : Function.Injective pos) (hft : Function.Injective w785716) (hdisj : ∀ α β, pos α ≠ w785716 β) (s : ℕ)
    (hs : ∀ α, s ∣ w340002 (pos α) ∧ s ∣ w340002 (w785716 α)) [∀ α, NeZero (w340002 (pos α) / s)] (ω : ℕ) [NeZero ω]
    (W : κ → w131897 → w778835 w.D ω) (w300802 : w369767 (fun o => ((fun γ => X γ o), (fun α => W α o)))) (w827117 : s ∣ ω) :
    ∃ (X₀ : ∀ α, w131897 → w778835 w.D (w340002 (w785716 α))) (Z : ∀ α, w131897 → w778835 w.D (w340002 (pos α) / s)),
      w369767 (fun o => ((fun γ => X γ o), fun α => X₀ α o)) ∧
      (∀ (S : Finset κ) (α₀ : κ), α₀ ∉ S →
        w369767 (fun o => ((fun α => w640443 w S X₀ (w993869 w X pos W) α o), Z α₀ o))) ∧
      (∀ S : Finset κ, w369767 (fun o α => w640443 w S X₀ (w993869 w X pos W) α o)) ∧
      ∀ α, v780494 (fun o => w.w623945 1 (w993869 w X pos W α) o ≠ w.w623945 1 (X₀ α) o + (s : 𝓞 L) * w.w623945 1 (Z α) o) ≤
        Fintype.card w.D * (w340002 (w785716 α) : ℝ) / w340002 (pos α) := by
  classical
  have w221876 : ∀ α, NeZero (w340002 (w785716 α) / s) := fun α => ⟨by
    have h1 := (hs α).2
    have hq : 0 < w340002 (w785716 α) := Nat.pos_of_ne_zero (NeZero.ne _)
    have hs' : 0 < s := Nat.pos_of_ne_zero (by
      rintro rfl
      exact (NeZero.ne (w340002 (w785716 α))) (zero_dvd_iff.mp h1))
    exact (Nat.div_pos (Nat.le_of_dvd hq h1) hs').ne'⟩
  have w919033 := (w250976 (E := fun o γ => X γ o) (E' := fun o α => W α o)).mp w300802
  obtain ⟨w815779, w527015, w766830⟩ := w919033
  obtain ⟨w816339, w286941, w384496⟩ := w264918 (∀ α, w778835 w.D (w340002 (w785716 α) / s))
    (Z := v908891 (fun o γ => X γ o) (fun o α => W α o)) w300802.1
  have w365658 : Indep w816339 (fun o γ => X γ o) := w384496.mono (w656511 _) (w918754 _ _)
  have w511750 : Indep w816339 (fun o α => W α o) := w384496.mono (w656511 _) (w240671 _ _)
  have w631102 : w369767 (fun o α => X (pos α) o) := w973670.w051669 w340002 pos hpos X w815779
  have w990265 : w704569 (fun o α => X (pos α) o) (fun o γ => X γ o) := fun o o' h =>
    funext fun α => congrFun h (pos α)
  have w595294 : w369767 (v908891 (fun o α => X (pos α) o) w816339) :=
    w250976.mpr ⟨w631102, w286941, (w365658.mono (w656511 _) w990265).symm⟩
  have w641959 : Indep (v908891 w816339 (fun o γ => X γ o)) (fun o α => W α o) := (Indep.v084743 w384496 w766830).1
  have w600984 : Indep (v908891 (fun o α => X (pos α) o) w816339) (fun o α => W α o) :=
    w641959.mono (fun o o' h => by
      simp only [v908891, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun α => congrFun h.2 (pos α), h.1⟩) (w656511 _)
  have hTR : w369767 (v908891 (fun o α => w993869 w X pos W α o) w816339) := by
    have := (Indep.w381272 w595294 w600984 (fun v => Equiv.prodCongr
      (Equiv.addRight (fun α => w909024 (w.v072991 1) (w340002 (pos α)) (-(w136914 (w.v072991 1) (v α))))) (Equiv.refl _))).1
    exact this
  obtain ⟨w000959, -, w898590⟩ := w250976.mp hTR
  have hXZ : w369767 (v908891 (fun o α => (w888436 s (w993869 w X pos W α o) (w816339 o α) : w778835 w.D (w340002 (w785716 α))))
      (fun o α => (w839420 s (w993869 w X pos W α o) (w816339 o α) : w778835 w.D (w340002 (pos α) / s)))) :=
    w973670.w916012 s (fun α => w340002 (pos α)) (fun α => w340002 (w785716 α)) hs
      (T := w993869 w X pos W) (R := fun α o => w816339 o α) hTR
  have w027095 : ∀ S : Finset κ, w369767 (v908891 (fun o (a : {α // α ∈ S}) => w993869 w X pos W a o)
      (v908891 (fun o (a : {α // α ∉ S}) => (w888436 s (w993869 w X pos W a o) (w816339 o a) : w778835 w.D (w340002 (w785716 a))))
        (fun o (a : {α // α ∉ S}) =>
          (w839420 s (w993869 w X pos W a o) (w816339 o a) : w778835 w.D (w340002 (pos a) / s))))) := by
    intro S
    have hP : w369767 (v908891 (fun o (a : {α // α ∈ S}) => w993869 w X pos W a o)
        (v908891 (fun o (a : {α // α ∉ S}) => w993869 w X pos W a o) (fun o (a : {α // α ∉ S}) => w816339 o a))) := by
      let p : ((∀ α, w778835 w.D (w340002 (pos α))) × (∀ α, w778835 w.D (w340002 (w785716 α) / s))) →+
          ((∀ a : {α // α ∈ S}, w778835 w.D (w340002 (pos a))) × ((∀ a : {α // α ∉ S}, w778835 w.D (w340002 (pos a))) ×
            (∀ a : {α // α ∉ S}, w778835 w.D (w340002 (w785716 a) / s)))) :=
        { toFun := fun y => (fun a => y.1 a, (fun a => y.1 a, fun a => y.2 a)), map_zero' := rfl,
          map_add' := fun _ _ => rfl }
      have hp : Function.Surjective p := by
        intro z
        refine ⟨(fun α => if h : α ∈ S then z.1 ⟨α, h⟩ else z.2.1 ⟨α, h⟩,
          fun α => if h : α ∈ S then 0 else z.2.2 ⟨α, h⟩), ?_⟩
        refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
        · simp [p, a.2]
        · simp [p, a.2]
        · simp [p, a.2]
      have := hTR.comp (w904530 p hp)
      exact this
    exact w973670.w533177 s (fun a : {α // α ∉ S} => w340002 (pos a)) (fun a => w340002 (w785716 a))
      (fun a => hs a) (T := fun a o => w993869 w X pos W a o) (R := fun a o => w816339 o a) _ hP
  refine ⟨fun α o => w888436 s (w993869 w X pos W α o) (w816339 o α),
    fun α o => w839420 s (w993869 w X pos W α o) (w816339 o α), ?_, ?_, ?_, ?_⟩
  ·
    have w638893 : w369767 (v908891 (fun o α => W α o) w816339) := w250976.mpr ⟨w527015, w286941, w511750.symm⟩
    have w826808 : Indep (v908891 (fun o α => W α o) w816339) (fun o γ => X γ o) := by
      have h1 : Indep w816339 (v908891 (fun o α => W α o) (fun o γ => X γ o)) :=
        w384496.mono (w656511 _) (fun o o' h => by
          simp only [v908891, Prod.mk.injEq] at h ⊢
          exact ⟨h.2, h.1⟩)
      exact (Indep.v084743 h1 w766830.symm).1.mono (fun o o' h => by
        simp only [v908891, Prod.mk.injEq] at h ⊢
        exact ⟨h.2, h.1⟩) (w656511 _)
    have w800729 := (Indep.w381272 w638893 w826808 (fun x => Equiv.prodCongr
      (Equiv.subLeft (fun α j => ((((x (pos α) j).val : ℕ)) : ZMod ω))) (Equiv.refl _))).2
    have hind : Indep (fun o γ => X γ o)
        (fun o α => (w888436 s (w993869 w X pos W α o) (w816339 o α) : w778835 w.D (w340002 (w785716 α)))) := by
      refine (w800729.mono ?_ (w656511 _)).symm
      intro o o' h
      simp only [v908891, Equiv.prodCongr_apply, Prod.map, Equiv.subLeft_apply, Equiv.refl_apply,
        Prod.mk.injEq] at h
      funext α j
      have h1 : ((((X (pos α) o j).val : ℕ)) : ZMod ω) - W α o j =
          ((((X (pos α) o' j).val : ℕ)) : ZMod ω) - W α o' j := congrFun (congrFun h.1 α) j
      simp only [w888436]
      rw [w187882 w X pos W α (hs α).1 w827117 o j, w187882 w X pos W α (hs α).1 w827117 o' j, h1, h.2]
    exact w250976.mpr ⟨w815779, w812984 hXZ, hind⟩
  · intro S α₀ hα₀
    have hV := w027095 S
    let q : ((∀ a : {α // α ∈ S}, w778835 w.D (w340002 (pos a))) × ((∀ a : {α // α ∉ S}, w778835 w.D (w340002 (w785716 a))) ×
        (∀ a : {α // α ∉ S}, w778835 w.D (w340002 (pos a) / s)))) →+
        (((∀ a : {α // α ∈ S}, w778835 w.D (w340002 (pos a))) × (∀ a : {α // α ∉ S}, w778835 w.D (w340002 (w785716 a)))) ×
          w778835 w.D (w340002 (pos α₀) / s)) :=
      { toFun := fun y => ((y.1, y.2.1), y.2.2 ⟨α₀, hα₀⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hq : Function.Surjective q := fun z =>
      ⟨(z.1.1, (z.1.2, Pi.single (⟨α₀, hα₀⟩ : {α // α ∉ S}) z.2)), by simp [q]⟩
    have h2 := hV.comp (w904530 q hq)
    exact w973670.w821906 w S (fun α o => w888436 s (w993869 w X pos W α o) (w816339 o α))
      (w993869 w X pos W) (fun o => w839420 s (w993869 w X pos W α₀ o) (w816339 o α₀)) h2
  · intro S
    have hV := w027095 S
    let q : ((∀ a : {α // α ∈ S}, w778835 w.D (w340002 (pos a))) × ((∀ a : {α // α ∉ S}, w778835 w.D (w340002 (w785716 a))) ×
        (∀ a : {α // α ∉ S}, w778835 w.D (w340002 (pos a) / s)))) →+
        ((∀ a : {α // α ∈ S}, w778835 w.D (w340002 (pos a))) × (∀ a : {α // α ∉ S}, w778835 w.D (w340002 (w785716 a)))) :=
      { toFun := fun y => (y.1, y.2.1), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hq : Function.Surjective q := fun z => ⟨(z.1, (z.2, 0)), rfl⟩
    have h2 := hV.comp (w904530 q hq)
    exact w973670.w104473 w S (fun α o => w888436 s (w993869 w X pos W α o) (w816339 o α))
      (w993869 w X pos W) h2
  · intro α
    have w770479 : w369767 (w993869 w X pos W α) := (w834876.mp w000959).1 α
    have w273804 : w369767 (fun o => w816339 o α) := (w834876 (E := fun α o => w816339 o α)).mp w286941 |>.1 α
    have w003313 : Indep (w993869 w X pos W α) (fun o => w816339 o α) :=
      w898590.mono (fun o o' h => congrFun h α) (fun o o' h => congrFun h α)
    exact w526874 (w.v072991 1) (hs α).1 (hs α).2 w770479 w273804 w003313

end w883580.Field.v690086.w993584.w696642

import P.M16209

noncomputable section

namespace w439130.w902588.v581810

open Module
open scoped Classical

namespace w362164

variable {k X Y W : Type} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup W] [Module k W]

theorem w549357 (hf : w980313) {E : X →ₗ[k] Y} (E' : Y →ₗ[k] W) (h : w989995 E) : w989995 (E' ∘ₗ E) :=
  (hf k X Y).2.1 W E E' (Or.inl h)

theorem w603601 (hf : w980313) (E : X →ₗ[k] Y) {E' : Y →ₗ[k] W} (h : w989995 E') : w989995 (E' ∘ₗ E) :=
  (hf k X Y).2.1 W E E' (Or.inr h)

theorem w320376 (hf : w980313) {E E' : X →ₗ[k] Y} (h : w989995 E) (h' : w989995 E') : w989995 (E + E') :=
  ((hf k X Y).1 E E' h h').1

theorem w045055 (hf : w980313) {E E' : X →ₗ[k] Y} (h : w989995 E) (h' : w989995 E') : w989995 (E - E') :=
  ((hf k X Y).1 E E' h h').2

theorem w329182 (hf : w980313) {E E' : End k X} (h : w989995 E) (h' : w989995 E') :
    w555425 (E + E') = w555425 E + w555425 E' :=
  ((hf k X X).2.2.1 E E' 0 h h').1

theorem w588432 (hf : w980313) {E E' : End k X} (h : w989995 E) (h' : w989995 E') :
    w555425 (E - E') = w555425 E - w555425 E' :=
  ((hf k X X).2.2.1 E E' 0 h h').2.1

theorem w973092 (hf : w980313) (u : X →ₗ[k] Y) (v : Y →ₗ[k] X) (hu : w989995 u) :
    w555425 (u ∘ₗ v) = w555425 (v ∘ₗ u) :=
  (hf k X Y).2.2.2.1 u v hu

end w362164

open w362164 in
theorem w239884 : w234306 := by
  intro hf k A V _ _ _ _ _ p s T T' U U' hps hT hT'
  obtain ⟨he, w681963⟩ := hps
  have w177024 : ∀ (T : End k A) (U : End k V), w989995 (p ∘ₗ T - U ∘ₗ p) → w989995 (p ∘ₗ T ∘ₗ s - U) := by
    intro T U h
    have eq : p ∘ₗ T ∘ₗ s - U = (p ∘ₗ T - U ∘ₗ p) ∘ₗ s - U ∘ₗ (LinearMap.id - p ∘ₗ s) := by
      ext x; simp
    rw [eq]
    exact w045055 hf (w603601 hf s h) (w549357 hf U w681963)
  have key : ∀ (T T' : End k A) (U U' : End k V), w989995 (p ∘ₗ T - U ∘ₗ p) → w989995 (p ∘ₗ T' - U' ∘ₗ p) →
      w989995 (p ∘ₗ (T * T') ∘ₗ s - U * U') ∧
      w678457 p s (T * T') (U * U') = w555425 ((LinearMap.id - s ∘ₗ p) ∘ₗ T ∘ₗ T') +
        w555425 ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T) -
        w555425 (((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T)) +
        w555425 ((p ∘ₗ T ∘ₗ s - U) ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) + w555425 ((p ∘ₗ T ∘ₗ s - U) ∘ₗ U') +
        w555425 (U ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) := by
    intro T T' U U' h h'
    have hE := w177024 T U h
    have w745764 := w177024 T' U' h'
    have eq : p ∘ₗ (T * T') ∘ₗ s - U * U' = (((p ∘ₗ T ∘ₗ s - U) ∘ₗ (p ∘ₗ T' ∘ₗ s - U') +
        (p ∘ₗ T ∘ₗ s - U) ∘ₗ U') + U ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) +
        (p ∘ₗ T) ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s) := by
      ext x; simp; abel
    have h1 := w603601 hf (p ∘ₗ T' ∘ₗ s - U') hE
    have h2 := w603601 hf U' hE
    have h3 := w549357 hf U w745764
    have h4 := w603601 hf (T' ∘ₗ s) he
    have h5 := w549357 hf (p ∘ₗ T) h4
    refine ⟨eq ▸ w320376 hf (w320376 hf (w320376 hf h1 h2) h3) h5, ?_⟩
    have w169351 : w555425 ((p ∘ₗ T) ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s)) =
        w555425 ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T) -
        w555425 (((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T)) := by
      rw [← w973092 hf _ _ h4]
      have w651116 : ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s) ∘ₗ (p ∘ₗ T) =
          (LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T -
          ((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T) := by
        ext x; simp; abel
      rw [w651116, w588432 hf (w603601 hf (T' ∘ₗ T) he)
        (w549357 hf ((LinearMap.id - s ∘ₗ p) ∘ₗ T') (w603601 hf T he))]
    show w555425 ((LinearMap.id - s ∘ₗ p) ∘ₗ T ∘ₗ T') + w555425 (p ∘ₗ (T * T') ∘ₗ s - U * U') = _
    rw [eq, w329182 hf (w320376 hf (w320376 hf h1 h2) h3) h5, w329182 hf (w320376 hf h1 h2) h3,
      w329182 hf h1 h2, w169351]
    ring
  obtain ⟨w456038, r1⟩ := key T T' U U' hT hT'
  obtain ⟨w475049, r2⟩ := key T' T U' U hT' hT
  have hE := w177024 T U hT
  have w745764 := w177024 T' U' hT'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have lsub : w678457 p s (T * T' - T' * T) (U * U' - U' * U) =
        w678457 p s (T * T') (U * U') - w678457 p s (T' * T) (U' * U) := by
      unfold w678457
      have w087246 : (LinearMap.id - s ∘ₗ p) ∘ₗ (T * T' - T' * T) =
          (LinearMap.id - s ∘ₗ p) ∘ₗ (T * T') - (LinearMap.id - s ∘ₗ p) ∘ₗ (T' * T) :=
        LinearMap.comp_sub _ _ _
      have w105579 : p ∘ₗ (T * T' - T' * T) ∘ₗ s - (U * U' - U' * U) =
          (p ∘ₗ (T * T') ∘ₗ s - U * U') - (p ∘ₗ (T' * T) ∘ₗ s - U' * U) := by
        ext x; simp; abel
      rw [w087246, w105579, w588432 hf (w603601 hf _ he) (w603601 hf _ he), w588432 hf w456038 w475049]
      ring
    have s1 := w973092 hf ((LinearMap.id - s ∘ₗ p) ∘ₗ T) ((LinearMap.id - s ∘ₗ p) ∘ₗ T')
      (w603601 hf T he)
    have s2 := w973092 hf (p ∘ₗ T' ∘ₗ s - U') (p ∘ₗ T ∘ₗ s - U) w745764
    have w624511 := w973092 hf (p ∘ₗ T ∘ₗ s - U) U' hE
    have w886459 := w973092 hf (p ∘ₗ T' ∘ₗ s - U') U w745764
    rw [lsub, r1, r2, s1, s2, ← w624511, w886459]
    ring
  · have eq : p ∘ₗ (T * T' - T' * T) - (U * U' - U' * U) ∘ₗ p =
        ((p ∘ₗ T - U ∘ₗ p) ∘ₗ T' + U ∘ₗ (p ∘ₗ T' - U' ∘ₗ p)) -
        ((p ∘ₗ T' - U' ∘ₗ p) ∘ₗ T + U' ∘ₗ (p ∘ₗ T - U ∘ₗ p)) := by
      ext x; simp; abel
    rw [eq]
    exact w045055 hf (w320376 hf (w603601 hf T' hT) (w549357 hf U hT'))
      (w320376 hf (w603601 hf T hT') (w549357 hf U' hT))
  · unfold w678457
    have w087246 : (LinearMap.id - s ∘ₗ p) ∘ₗ (T + T') =
        (LinearMap.id - s ∘ₗ p) ∘ₗ T + (LinearMap.id - s ∘ₗ p) ∘ₗ T' := LinearMap.comp_add _ _ _
    have w105579 : p ∘ₗ (T + T') ∘ₗ s - (U + U') = (p ∘ₗ T ∘ₗ s - U) + (p ∘ₗ T' ∘ₗ s - U') := by
      ext x; simp; abel
    rw [w087246, w105579, w329182 hf (w603601 hf _ he) (w603601 hf _ he), w329182 hf hE w745764]
    ring
  · intro w070701 h
    unfold w678457
    have q : p ∘ₗ T ∘ₗ s - w070701 = (p ∘ₗ T ∘ₗ s - U) + (U - w070701) := by abel
    rw [q, w329182 hf hE h]
    ring

end w439130.w902588.v581810

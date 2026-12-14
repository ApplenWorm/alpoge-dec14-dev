import P.M83051

namespace w439130.w902588

open scoped Classical

namespace w699971

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

private def w205950 (x : Module.End k V) : Prop := FiniteDimensional k (LinearMap.range x)

private theorem w205950.v731108 {x y : Module.End k V} (hy : w205950 y) : w205950 (x * y) := by
  unfold w205950 at *
  rw [Module.End.mul_eq_comp, LinearMap.range_comp]
  infer_instance

private theorem w205950.v229617 {x y : Module.End k V} (hx : w205950 x) : w205950 (x * y) := by
  unfold w205950 at *
  rw [Module.End.mul_eq_comp]
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range y x)

private theorem w205950.add {x y : Module.End k V} (hx : w205950 x) (hy : w205950 y) :
    w205950 (x + y) := by
  unfold w205950 at *
  exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le x y)

private theorem w205950.v480196 {x : Module.End k V} (hx : w205950 x) : w205950 (-x) := by
  unfold w205950 at *
  rw [LinearMap.range_neg]
  exact hx

private theorem w205950.v121055 {x y : Module.End k V} (hx : w205950 x) (hy : w205950 y) :
    w205950 (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.v480196

private theorem w924649 {A W : Submodule k V} [FiniteDimensional k W] {z f q : Module.End k V}
    (hz : ∀ a ∈ A, z a = 0) (hq : ∀ v, q v ∈ A) (hf : ∀ a ∈ A, f a ∈ A ⊔ W) :
    w205950 (z * f * q) := by
  unfold w205950
  apply Submodule.finiteDimensional_of_le (S₂ := W.map z)
  rintro _ ⟨v, rfl⟩
  obtain ⟨a, ha, w, hw, h⟩ := Submodule.mem_sup.1 (hf _ (hq v))
  refine ⟨w, hw, ?_⟩
  simp only [Module.End.mul_apply]
  rw [← h, map_add, hz a ha, zero_add]

private theorem w573083 (hT : w264581) {x : Module.End k V} (W : Submodule k V)
    [FiniteDimensional k W] (hx : LinearMap.range x ≤ W) :
    w938062 x = LinearMap.trace k W
      (x.restrict (p := W) (q := W) (fun v _ => hx (LinearMap.mem_range_self x v))) :=
  (hT k V x W 1 (fun v _ => hx (LinearMap.mem_range_self x v)) inferInstance
    (fun v => by rw [pow_one]; exact hx (LinearMap.mem_range_self x v))).2

private theorem w876815 (hT : w264581) {x y : Module.End k V} (hx : w205950 x) (hy : w205950 y) :
    w938062 (x + y) = w938062 x + w938062 y := by
  unfold w205950 at hx hy
  have hxy : LinearMap.range (x + y) ≤ LinearMap.range x ⊔ LinearMap.range y :=
    LinearMap.range_add_le x y
  rw [w573083 hT _ hxy, w573083 hT (LinearMap.range x ⊔ LinearMap.range y) le_sup_left,
    w573083 hT (LinearMap.range x ⊔ LinearMap.range y) le_sup_right, ← map_add]
  rfl

private theorem w702486 (hT : w264581) {x : Module.End k V} (hx : w205950 x) :
    w938062 (-x) = -w938062 x := by
  unfold w205950 at hx
  have hn : LinearMap.range (-x) ≤ LinearMap.range x := by rw [LinearMap.range_neg]
  rw [w573083 hT _ hn, w573083 hT (LinearMap.range x) le_rfl, ← map_neg]
  rfl

private theorem w757730 (hT : w264581) {x y : Module.End k V} (hx : w205950 x) (hy : w205950 y) :
    w938062 (x - y) = w938062 x - w938062 y := by
  rw [sub_eq_add_neg, w876815 hT hx hy.v480196, w702486 hT hy, ← sub_eq_add_neg]

private theorem w001069 (hT : w264581) {x y : Module.End k V} (hy : w205950 y) :
    w938062 (x * y) = w938062 (y * x) := by
  unfold w205950 at hy
  have h1 : LinearMap.range (x * y) ≤ LinearMap.range y ⊔ (LinearMap.range y).map x := by
    rw [Module.End.mul_eq_comp, LinearMap.range_comp]
    exact le_sup_right
  have h2 : LinearMap.range (y * x) ≤ LinearMap.range y := by
    rw [Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range _ _
  rw [w573083 hT _ h1, w573083 hT _ h2]
  let Y : ↥(LinearMap.range y ⊔ (LinearMap.range y).map x) →ₗ[k] ↥(LinearMap.range y) :=
    (y.domRestrict _).codRestrict _ (fun v => LinearMap.mem_range_self y v)
  let X : ↥(LinearMap.range y) →ₗ[k] ↥(LinearMap.range y ⊔ (LinearMap.range y).map x) :=
    (x.domRestrict _).codRestrict _ (fun v => Submodule.mem_sup_right (Submodule.mem_map_of_mem v.2))
  have e1 : (x * y).restrict (p := LinearMap.range y ⊔ (LinearMap.range y).map x)
      (q := LinearMap.range y ⊔ (LinearMap.range y).map x)
      (fun v _ => h1 (LinearMap.mem_range_self (x * y) v)) = X ∘ₗ Y := rfl
  have e2 : (y * x).restrict (p := LinearMap.range y) (q := LinearMap.range y)
      (fun v _ => h2 (LinearMap.mem_range_self (y * x) v)) = Y ∘ₗ X := rfl
  rw [e1, e2, LinearMap.trace_comp_comm']

private theorem w995384 (hT : w264581) {x y : Module.End k V}
    (h : w205950 x ∨ w205950 y) :
    w205950 (x * y - y * x) ∧ w938062 (x * y - y * x) = 0 := by
  rcases h with hx | hy
  · refine ⟨hx.v229617.v121055 hx.v731108, ?_⟩
    rw [w757730 hT hx.v229617 hx.v731108, w001069 hT (x := y) hx, sub_self]
  · refine ⟨hy.v731108.v121055 hy.v229617, ?_⟩
    rw [w757730 hT hy.v731108 hy.v229617, w001069 hT hy, sub_self]

private theorem w936471 (hT : w264581) {A : Submodule k V} {p φ : Module.End k V}
    (hpid : ∀ v ∈ A, p v = v) (hφA : ∀ v, φ v ∈ A) (hr : w205950 (φ * p)) :
    w396093 φ ∧ w938062 φ = w938062 (φ * p) := by
  unfold w205950 at hr
  have w767853 : ∀ u ∈ LinearMap.range (φ * p), u ∈ A := by
    rintro _ ⟨v, rfl⟩
    exact hφA _
  have w458117 : ∀ u ∈ LinearMap.range (φ * p), φ u ∈ LinearMap.range (φ * p) := fun u hu =>
    ⟨u, by rw [Module.End.mul_apply, hpid u (w767853 u hu)]⟩
  have w462571 : ∀ v, (φ ^ 2) v ∈ LinearMap.range (φ * p) := fun v =>
    ⟨φ v, by rw [pow_two, Module.End.mul_apply, Module.End.mul_apply, hpid _ (hφA v)]⟩
  obtain ⟨h1, h2⟩ := hT k V φ _ 2 w458117 hr w462571
  refine ⟨h1, h2.trans ?_⟩
  rw [w573083 hT (LinearMap.range (φ * p)) le_rfl]
  congr 1
  ext u
  simp only [LinearMap.restrict_apply, Module.End.mul_apply, hpid _ (w767853 _ u.2)]

private theorem w172466 {A B X D : Submodule k V} (hX : IsCompl (A ⊓ B) X)
    (hD : IsCompl (A ⊔ B) D) : IsCompl A (B ⊓ X ⊔ D) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxA hxK
    obtain ⟨b, hb, d, hd, rfl⟩ := Submodule.mem_sup.1 hxK
    have w686377 : d ∈ A ⊔ B := by
      have : d = (b + d) - b := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hxA) (Submodule.mem_sup_right hb.1)
    have w579870 : d = 0 := Submodule.disjoint_def.1 hD.disjoint d w686377 hd
    subst w579870
    rw [add_zero] at hxA ⊢
    exact Submodule.disjoint_def.1 hX.disjoint b ⟨hxA, hb.1⟩ hb.2
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have w573381 : v ∈ A ⊔ B ⊔ D := by rw [hD.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, d, hd, rfl⟩ := Submodule.mem_sup.1 w573381
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    have hb' : b ∈ A ⊓ B ⊔ X := by rw [hX.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨c, hc, x, hx, rfl⟩ := Submodule.mem_sup.1 hb'
    have hxB : x ∈ B := by
      have : x = (c + x) - c := by abel
      rw [this]
      exact Submodule.sub_mem _ hb hc.2
    have : a + (c + x) + d = (a + c) + (x + d) := by abel
    rw [this]
    exact Submodule.add_mem_sup (Submodule.add_mem _ ha hc.1)
      (Submodule.add_mem_sup ⟨hxB, hx⟩ hd)

private theorem w110154 (A B : Submodule k V) [FiniteDimensional k ↥(A ⊓ B)]
    [FiniteDimensional k (V ⧸ (A ⊔ B))] :
    ∃ e t : Module.End k V, (∀ v, e v ∈ A) ∧ (∀ v ∈ A, e v = v) ∧ (∀ v, t v ∈ B) ∧
      (∀ v ∈ B, t v = v) ∧ w205950 (e + t - 1) := by
  obtain ⟨X, hX⟩ := Submodule.exists_isCompl (A ⊓ B)
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (A ⊔ B)
  have hA : IsCompl A (B ⊓ X ⊔ D) := w172466 hX hD
  have hB : IsCompl B (A ⊓ X ⊔ D) :=
    w172466 (by rwa [inf_comm]) (by rwa [sup_comm])
  have : FiniteDimensional k D :=
    LinearEquiv.finiteDimensional (Submodule.quotientEquivOfIsCompl _ _ hD)
  refine ⟨Submodule.projection A _ hA, Submodule.projection B _ hB,
    Submodule.projection_apply_mem hA, fun v w573381 => Submodule.projection_apply_left hA ⟨v, w573381⟩,
    Submodule.projection_apply_mem hB, fun v w573381 => Submodule.projection_apply_left hB ⟨v, w573381⟩, ?_⟩
  unfold w205950
  apply Submodule.finiteDimensional_of_le (S₂ := A ⊓ B ⊔ D)
  rintro _ ⟨v, rfl⟩
  have w573381 := Submodule.projection_add_projection_eq_self hA v
  have hK := Submodule.projection_apply_mem hA.symm v
  have ha := Submodule.projection_apply_mem hA v
  obtain ⟨b, hb, d, hd, w700477⟩ := Submodule.mem_sup.1 hK
  have ha' : Submodule.projection A _ hA v ∈ A ⊓ B ⊔ X := by
    rw [hX.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨c, hc, x, hx, hcx⟩ := Submodule.mem_sup.1 ha'
  have hxA : x ∈ A := by
    have : x = Submodule.projection A _ hA v - c := by rw [← hcx]; abel
    rw [this]
    exact Submodule.sub_mem _ ha hc.1
  have hvs : v = c + x + (b + d) := by rw [hcx, w700477, w573381]
  have htc : Submodule.projection B _ hB c = c := Submodule.projection_apply_left hB ⟨c, hc.2⟩
  have htx : Submodule.projection B _ hB x = 0 :=
    (Submodule.projection_apply_eq_zero_iff hB).2 (Submodule.mem_sup_left ⟨hxA, hx⟩)
  have w802162 : Submodule.projection B _ hB b = b := Submodule.projection_apply_left hB ⟨b, hb.1⟩
  have htd : Submodule.projection B _ hB d = 0 :=
    (Submodule.projection_apply_eq_zero_iff hB).2 (Submodule.mem_sup_right hd)
  have w107972 : (Submodule.projection A _ hA + Submodule.projection B _ hB - 1) v = c - d := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply]
    rw [← hcx]
    conv_lhs => rw [hvs]
    rw [map_add, map_add, map_add, htc, htx, w802162, htd]
    abel
  rw [w107972]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left hc) (Submodule.mem_sup_right hd)

private theorem w061464 (hT : w264581) {e t f g : Module.End k V}
    (hfg : f * g = g * f) (htf : t * f * t = f * t) (w111155 : t * g * t = g * t)
    (hε : w205950 (e + t - 1)) :
    w205950 (e * f * e * g - e * g * e * f) ∧ w938062 (e * f * e * g - e * g * e * f) = 0 := by
  have expand : ∀ σ ε : Module.End k V,
      (σ + ε) * f * (σ + ε) * g - (σ + ε) * g * (σ + ε) * f =
        (σ * f * σ * g - σ * g * σ * f) + ((σ * f) * (ε * g) - (ε * g) * (σ * f)) +
          ((σ * g) * (ε * f) - (ε * f) * (σ * g)) * (-1) + ((ε * f) * (ε * g) - (ε * g) * (ε * f)) := by
    intro σ ε
    noncomm_ring
  have w579418 : (1 - t) * f * (1 - t) * g - (1 - t) * g * (1 - t) * f = 0 := by
    have h : (1 - t) * f * (1 - t) * g - (1 - t) * g * (1 - t) * f =
        (1 - t) * (f * g - g * f) - (f * t - t * f * t) * g + (g * t - t * g * t) * f := by
      noncomm_ring
    rw [h, hfg, htf, w111155]
    simp
  have he : e = (1 - t) + (e + t - 1) := by abel
  have hφ := expand (1 - t) (e + t - 1)
  rw [← he, w579418, zero_add] at hφ
  rw [hφ]
  obtain ⟨r1, t1⟩ := w995384 hT (x := (1 - t) * f) (y := (e + t - 1) * g)
    (Or.inr hε.v229617)
  obtain ⟨r2, t2⟩ := w995384 hT (x := (1 - t) * g) (y := (e + t - 1) * f)
    (Or.inr hε.v229617)
  obtain ⟨w080042, w823203⟩ := w995384 hT (x := (e + t - 1) * f) (y := (e + t - 1) * g)
    (Or.inr hε.v229617)
  refine ⟨(r1.add r2.v229617).add w080042, ?_⟩
  rw [w876815 hT (r1.add r2.v229617) w080042, w876815 hT r1 r2.v229617, mul_neg_one,
    w702486 hT r2, t1, t2, w823203]
  simp

private theorem w690490 (hT : w264581) {p e f g : Module.End k V}
    (hee : e * e = e) (hep : e * p = p)
    (w641150 : w205950 ((p - e) * f * e)) (w375690 : w205950 ((p - e) * g * e))
    (w063781 : w205950 (e * f * e * g - e * g * e * f)) :
    w938062 ((p * f * p * g - p * g * p * f) * e) = w938062 (e * f * e * g - e * g * e * f) := by
  have hee' : ∀ x, e * (e * x) = e * x := fun x => by rw [← mul_assoc, hee]
  have hed : e * (p - e) = p - e := by rw [mul_sub, hep, hee]
  have w192981 : ∀ x, e * ((p - e) * x) = (p - e) * x := fun x => by rw [← mul_assoc, hed]
  have split : (p * f * p * g - p * g * p * f) * e =
      (e * f * e * g - e * g * e * f) * e +
        ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) +
        (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) +
        ((p - e) * f * (p - e) * g * e - (p - e) * g * (p - e) * f * e) := by
    noncomm_ring
  have w409523 : w205950 ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) :=
    w375690.v731108.v121055 w375690.v229617
  have c1 : w938062 ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) = 0 := by
    rw [w757730 hT w375690.v731108 w375690.v229617, w001069 hT w375690,
      ← w001069 hT (x := f * e) w375690]
    have h1 : (p - e) * g * e * (e * f) = (p - e) * g * e * f := by simp only [mul_assoc, hee']
    have h2 : f * e * ((p - e) * g * e) = f * ((p - e) * g * e) := by simp only [mul_assoc, w192981]
    rw [h1, h2, w001069 hT w375690, sub_self]
  have w525836 : w205950 (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) :=
    w641150.v229617.v121055 w641150.v731108
  have c2 : w938062 (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) = 0 := by
    rw [w757730 hT w641150.v229617 w641150.v731108, w001069 hT (x := e * g) w641150,
      ← w001069 hT (x := g * e) w641150]
    have h1 : (p - e) * f * e * (e * g) = (p - e) * f * e * g := by simp only [mul_assoc, hee']
    have h2 : g * e * ((p - e) * f * e) = g * ((p - e) * f * e) := by simp only [mul_assoc, w192981]
    rw [h1, h2, w001069 hT w641150, sub_self]
  have h3 : (p - e) * f * (p - e) * g * e - (p - e) * g * (p - e) * f * e =
      ((p - e) * f * e) * ((p - e) * g * e) - ((p - e) * g * e) * ((p - e) * f * e) := by
    simp only [mul_assoc, w192981]
  obtain ⟨w974734, w915672⟩ := w995384 hT (x := (p - e) * f * e)
    (y := (p - e) * g * e) (Or.inl w641150)
  rw [← h3] at w974734 w915672
  have w994473 : w205950 ((e * f * e * g - e * g * e * f) * e) := w063781.v229617
  have c0 : w938062 ((e * f * e * g - e * g * e * f) * e) = w938062 (e * f * e * g - e * g * e * f) := by
    rw [← w001069 hT w063781]
    congr 1
    simp only [mul_sub, mul_assoc, hee']
  rw [split, w876815 hT ((w994473.add w409523).add w525836) w974734, w876815 hT (w994473.add w409523) w525836,
    w876815 hT w994473 w409523, c0, c1, c2, w915672]
  simp

end w699971

open w699971 in
theorem w527984 : w509810 := by
  intro hT k V _ _ _ A B p f g w840784 hpid _ _ hfB hgB hfg w716797 w948687
  obtain ⟨w696482, _, hfA⟩ := w716797
  obtain ⟨w514300, _, hgA⟩ := w948687
  have hfg' : f * g = g * f := hfg
  obtain ⟨e, t, w703266, w317787, w371273, w083277, hε⟩ := w110154 A B
  have hee : e * e = e := LinearMap.ext fun v => w317787 _ (w703266 v)
  have hpe : p * e = e := LinearMap.ext fun v => hpid _ (w703266 v)
  have hep : e * p = p := LinearMap.ext fun v => w317787 _ (w840784 v)
  have htf : t * f * t = f * t := LinearMap.ext fun v => w083277 _ (hfB _ (w371273 v))
  have w111155 : t * g * t = g * t := LinearMap.ext fun v => w083277 _ (hgB _ (w371273 v))
  have hkp : ∀ a ∈ A, (1 - p) a = 0 := fun a ha => by
    rw [LinearMap.sub_apply, Module.End.one_apply, hpid a ha, sub_self]
  have w453312 : ∀ a ∈ A, (p - e) a = 0 := fun a ha => by
    rw [LinearMap.sub_apply, hpid a ha, w317787 a ha, sub_self]
  have w785338 : w205950 ((1 - p) * f * p) := w924649 hkp w840784 hfA
  have w510753 : w205950 ((1 - p) * g * p) := w924649 hkp w840784 hgA
  have w641150 : w205950 ((p - e) * f * e) := w924649 w453312 w703266 hfA
  have w375690 : w205950 ((p - e) * g * e) := w924649 w453312 w703266 hgA
  have w798089 : w205950 ((p * f * p * g - p * g * p * f) * p) := by
    have h : (p * f * p * g - p * g * p * f) * p =
        p * g * ((1 - p) * f * p) - p * f * ((1 - p) * g * p) + p * (f * g - g * f) * p := by
      noncomm_ring
    rw [h, hfg', sub_self, mul_zero, zero_mul, add_zero]
    exact w785338.v731108.v121055 w510753.v731108
  have hφA : ∀ v, (p * f * p * g - p * g * p * f) v ∈ A := fun v => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply]
    exact A.sub_mem (w840784 _) (w840784 _)
  show w396093 (p * f * p * g - p * g * p * f) ∧ w938062 (p * f * p * g - p * g * p * f) = 0
  obtain ⟨hfin, w592256⟩ := w936471 hT hpid hφA w798089
  refine ⟨hfin, ?_⟩
  have step : w938062 ((p * f * p * g - p * g * p * f) * p) =
      w938062 ((p * f * p * g - p * g * p * f) * e) := by
    rw [← hpe, ← mul_assoc, ← w001069 hT (x := e) w798089]
    congr 1
    simp only [mul_sub, sub_mul, ← mul_assoc, hep]
  obtain ⟨w063781, w579418⟩ := w061464 hT hfg' htf w111155 hε
  rw [w592256, step, w690490 hT hee hep w641150 w375690 w063781, w579418]

end w439130.w902588

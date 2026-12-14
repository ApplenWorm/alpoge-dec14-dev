import P.M83051
import P.M32220

namespace w439130.w902588

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem w375154 {V : Type} [AddCommGroup V] [Module k V]
    (A B X : Submodule k V) (w611673 : A ≤ X) (hQ : FiniteDimensional k (V ⧸ (A ⊔ B)))
    (hXB : FiniteDimensional k ↥(X ⊓ B)) :
    ∃ W : Submodule k V, FiniteDimensional k W ∧ X ≤ A ⊔ W := by
  set p : Submodule k X := Submodule.comap X.subtype (A ⊔ B) with hp
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl p
  have w441061 : LinearMap.ker ((A ⊔ B).mkQ ∘ₗ X.subtype) = p := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hfin : FiniteDimensional k (X ⧸ p) := by
    rw [← w441061]
    exact Module.Finite.equiv (LinearMap.quotKerEquivRange _).symm
  have w290844 : FiniteDimensional k q := Module.Finite.equiv (Submodule.quotientEquivOfIsCompl p q hq)
  refine ⟨q.map X.subtype ⊔ (X ⊓ B), inferInstance, ?_⟩
  intro x hx
  have htop : (⟨x, hx⟩ : X) ∈ p ⊔ q := by rw [hq.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp htop
  have w793224 : (y : V) ∈ (A ⊔ B) ⊓ X := ⟨hy, y.2⟩
  rw [sup_inf_assoc_of_le B w611673] at w793224
  have hx' : x = (y : V) + (z : V) := by rw [← Submodule.coe_add, hyz]
  rw [hx']
  refine Submodule.add_mem _ ?_ ?_
  · refine (sup_le_sup_left ?_ A) w793224
    exact le_trans (by rw [inf_comm]) le_sup_right
  · exact Submodule.mem_sup_right (Submodule.mem_sup_left ⟨z, hz, rfl⟩)

private theorem w084443 (C : ↥(w165370 k F) →ₗ[k] ↥(w165370 k F))
    (c : w877358 k F → F →ₗ[k] F)
    (hC : ∀ v P, (C v : w877358 k F → F) P = c P ((v : w877358 k F → F) P)) (j : ℕ)
    (v : ↥(w165370 k F)) (P : w877358 k F) :
    ((C ^ j) v : w877358 k F → F) P = (c P ^ j) ((v : w877358 k F → F) P) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih => rw [pow_succ, Module.End.mul_apply, ih, hC, pow_succ, Module.End.mul_apply]

private theorem w913090 (P : w877358 k F) (w : F) :
    (Pi.single P w : w877358 k F → F) ∈ w165370 k F := by
  apply Submodule.subset_span
  refine (Set.finite_singleton P).subset fun Q hQ => ?_
  by_contra w713276
  exact hQ (by rw [Pi.single_eq_of_ne w713276]; exact Or.inl rfl)

private theorem w278073 (hT : w264581) (C : ↥(w165370 k F) →ₗ[k] ↥(w165370 k F))
    (c : w877358 k F → F →ₗ[k] F)
    (hC : ∀ v P, (C v : w877358 k F → F) P = c P ((v : w877358 k F → F) P))
    (S : Finset (w877358 k F)) (hS : ∀ P ∉ S, c P * c P = 0) (hP : ∀ P ∈ S, w396093 (c P)) :
    w396093 C ∧ w938062 C = ∑ P ∈ S, w938062 (c P) := by
  choose n hn using hP
  let m : w877358 k F → ℕ := fun P => if h : P ∈ S then n P h else 0
  let w696482 : w877358 k F → Submodule k F :=
    fun P => if P ∈ S then LinearMap.range (c P ^ m P) else ⊥
  have w351207 : ∀ P (h : P ∈ S), m P = n P h := fun P h => by simp [m, h]
  have w624969 : ∀ P ∈ S, w696482 P = LinearMap.range (c P ^ m P) := fun P h => by simp [w696482, h]
  have w978380 : ∀ P ∉ S, w696482 P = ⊥ := fun P h => by simp [w696482, h]
  have w259986 : ∀ P ∈ S, FiniteDimensional k ↥(w696482 P) := fun P h => by
    rw [w624969 P h, w351207 P h]; exact hn P h
  have w628194 : ∀ P, ∀ w ∈ w696482 P, c P w ∈ w696482 P := by
    intro P w hw
    by_cases h : P ∈ S
    · rw [w624969 P h] at hw ⊢
      obtain ⟨u, rfl⟩ := hw
      refine ⟨c P u, ?_⟩
      have := congrArg (fun φ : F →ₗ[k] F => φ u) ((Commute.refl (c P)).pow_left (m P)).eq
      simpa using this
    · rw [w978380 P h, Submodule.mem_bot] at hw ⊢
      rw [hw, map_zero]
  let W : Submodule k ↥(w165370 k F) := (Submodule.pi Set.univ w696482).comap (w165370 k F).subtype
  have w413239 : ∀ v, v ∈ W ↔ ∀ P, (v : w877358 k F → F) P ∈ w696482 P := by
    intro v; simp [W, Submodule.mem_pi]
  have hinv : ∀ v ∈ W, C v ∈ W := by
    intro v w573381
    rw [w413239] at w573381 ⊢
    intro P
    rw [hC]
    exact w628194 P _ (w573381 P)
  have w462571 : ∀ v, (C ^ ((∑ P ∈ S, m P) + 2)) v ∈ W := by
    intro v
    rw [w413239]
    intro P
    rw [w084443 C c hC]
    by_cases h : P ∈ S
    · rw [w624969 P h]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
        ((Finset.single_le_sum (fun Q _ => Nat.zero_le (m Q)) h).trans (Nat.le_add_right _ 2))
      rw [hd, pow_add, Module.End.mul_apply]
      exact LinearMap.mem_range_self _ _
    · rw [w978380 P h, Submodule.mem_bot, pow_add, pow_two, hS P h, mul_zero, LinearMap.zero_apply]
  let pr : ∀ P, ↥W →ₗ[k] ↥(w696482 P) := fun P => LinearMap.codRestrict (w696482 P)
    ((LinearMap.proj P).comp ((w165370 k F).subtype.comp W.subtype)) (fun v => (w413239 v.1).1 v.2 P)
  have w011018 : ∀ P (w : ↥(w696482 P)), (⟨Pi.single P (w : F), w913090 P w⟩ : ↥(w165370 k F)) ∈ W := by
    intro P w
    rw [w413239]
    intro Q
    by_cases hQ : Q = P
    · subst hQ; simp
    · simp only [Pi.single_eq_of_ne hQ]; exact (w696482 Q).zero_mem
  let ι : ∀ P, ↥(w696482 P) →ₗ[k] ↥W := fun P => LinearMap.codRestrict W
    (LinearMap.codRestrict (w165370 k F) ((LinearMap.single k (fun _ : w877358 k F => F) P).comp
      (w696482 P).subtype) (fun w => w913090 P w)) (fun w => w011018 P w)
  have w125707 : ∀ P (w : ↥(w696482 P)), (((ι P w : ↥(w165370 k F))) : w877358 k F → F) = Pi.single P (w : F) :=
    fun P w => rfl
  have w742539 : ∀ P (v : ↥W), ((pr P v : F)) = ((v : ↥(w165370 k F)) : w877358 k F → F) P :=
    fun P v => rfl
  have hsum : ∀ v : ↥W, ∑ P ∈ S, ι P (pr P v) = v := by
    intro v
    apply Subtype.ext; apply Subtype.ext; funext Q
    simp only [Submodule.coe_sum, Finset.sum_apply, w125707, w742539]
    rw [Finset.sum_pi_single]
    split_ifs with hQ
    · rfl
    · have := (w413239 v.1).1 v.2 Q
      rw [w978380 Q hQ, Submodule.mem_bot] at this
      exact this.symm
  have : ∀ P : ↥S, FiniteDimensional k ↥(w696482 (P : w877358 k F)) := fun P => w259986 P.1 P.2
  have w203051 : FiniteDimensional k ↥W := by
    refine FiniteDimensional.of_injective (LinearMap.pi fun P : ↥S => pr P.1) ?_
    intro v w hvw
    rw [← hsum v, ← hsum w]
    refine Finset.sum_congr rfl fun P hP => ?_
    have := congrFun hvw ⟨P, hP⟩
    simp only [LinearMap.pi_apply] at this
    rw [this]
  obtain ⟨hfin, w592256⟩ := hT k _ C W _ hinv w203051 w462571
  refine ⟨hfin, w592256.trans ?_⟩
  have hsplit : C.restrict hinv = ∑ P ∈ S, (C.restrict hinv ∘ₗ ι P) ∘ₗ pr P := by
    refine LinearMap.ext fun v => ?_
    conv_lhs => rw [← hsum v]
    rw [map_sum, LinearMap.sum_apply]
    rfl
  rw [hsplit, map_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  have := w259986 P hP
  rw [LinearMap.trace_comp_comm']
  have w803297 : ∀ w, (c P ^ m P) w ∈ w696482 P := by
    intro w; rw [w624969 P hP]; exact LinearMap.mem_range_self _ _
  rw [(hT k F (c P) (w696482 P) (m P) (w628194 P) (w259986 P hP) w803297).2]
  congr 1
  refine LinearMap.ext fun w => Subtype.ext ?_
  change ((C ((ι P w : ↥(w165370 k F)))) : w877358 k F → F) P = c P w
  rw [hC, w125707, Pi.single_eq_same]

private def w991099 (P : w877358 k F) : Submodule k F where
  carrier := P.R
  add_mem' := P.R.add_mem _ _
  zero_mem' := P.R.zero_mem
  smul_mem' c a ha := by
    rw [Algebra.smul_def]
    exact P.R.mul_mem _ _ (P.w329091 c) ha

private noncomputable def w246273 (P : w877358 k F) : F →ₗ[k] F :=
  (w991099 P).subtype ∘ₗ
    Submodule.projectionOnto _ _ (Submodule.exists_isCompl (w991099 P)).choose_spec

private theorem w493009 (P : w877358 k F) (v : F) : w246273 P v ∈ P.R := by
  simp only [w246273]
  exact (Submodule.projectionOnto _ _ (Submodule.exists_isCompl (w991099 P)).choose_spec v).2

private theorem w770879 (P : w877358 k F) {v : F} (w573381 : v ∈ P.R) : w246273 P v = v := by
  have := Submodule.projectionOnto_apply_left
    (Submodule.exists_isCompl (w991099 P)).choose_spec
    ⟨v, show v ∈ w991099 P from w573381⟩
  simpa [w246273] using congrArg Subtype.val this

private theorem w822692 {α : w877358 k F → F}
    (h : {P : w877358 k F | ¬ P.v494659 0 (α P)}.Finite) : α ∈ w165370 k F :=
  Submodule.subset_span h

private theorem w229919 {α : w877358 k F → F} : α ∈ v930599 k F ↔ ∃ h : F, ∀ P, α P = h := by
  simp only [v930599, LinearMap.mem_range]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, fun _ => rfl⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, funext fun P => (hh P).symm⟩

private def w389684 : Submodule k (w877358 k F → F) where
  carrier := {α | ∀ P, α P ∈ P.R}
  add_mem' ha hb P := P.R.add_mem _ _ (ha P) (hb P)
  zero_mem' P := P.R.zero_mem
  smul_mem' c α hα P := by
    show c • α P ∈ P.R
    rw [Algebra.smul_def]
    exact P.R.mul_mem _ _ (P.w329091 c) (hα P)

section w198344

variable [w030724 k F]


private theorem w231333 (w512847 : w660009) (c : F) :
    {P : w877358 k F | ¬ P.v494659 0 c}.Finite := by
  by_cases hc : c = 0
  · exact Set.Finite.subset Set.finite_empty fun P hP => hP (Or.inl hc)
  · exact (w512847 k F c hc).subset fun P hP h => hP (Or.inr (le_of_eq h.symm))

private theorem w573161 (hM : w458836) (w512847 : w660009) (c : F) {α : w877358 k F → F}
    (hα : α ∈ w165370 k F) : (fun P => c * α P) ∈ w165370 k F := by
  have h : w165370 k F ≤ (w165370 k F).comap
      (LinearMap.pi fun P : w877358 k F => LinearMap.mulLeft k c ∘ₗ LinearMap.proj P) := by
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine w822692 (((w231333 w512847 c).union hβ).subset fun P hP => ?_)
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hP (by simpa using P.w058150 hM h.1 h.2)
  exact h hα

private noncomputable def w576189 (hR : w420554) : ↥(w165370 k F) →ₗ[k] ↥(w165370 k F) :=
  (LinearMap.pi fun P : w877358 k F => w246273 P ∘ₗ LinearMap.proj P).restrict fun _ _ =>
    w822692 (Set.finite_empty.subset fun P hP =>
      hP ((hR k F P _).mp (w493009 P _)))

private noncomputable def w608277 (hM : w458836) (w512847 : w660009) (c : F) :
    ↥(w165370 k F) →ₗ[k] ↥(w165370 k F) :=
  (LinearMap.pi fun P : w877358 k F => LinearMap.mulLeft k c ∘ₗ LinearMap.proj P).restrict
    fun _ hα => w573161 hM w512847 c hα


private def w598425 (hM : w458836) (hA : w290944) (hC : w620385) (E : v211053 k F) :
    Submodule k (w877358 k F → F) where
  carrier := {α | ∀ P, P.v494659 (-(E P)) (α P)}
  add_mem' ha hb P := hA k F P _ _ _ (ha P) (hb P)
  zero_mem' P := Or.inl rfl
  smul_mem' c α hα P := by
    show P.v494659 _ (c • α P)
    rw [Algebra.smul_def]
    simpa using P.w058150 hM (P.w133803 hC c) (hα P)


private noncomputable def w467200 (hI : w312677) (E : v211053 k F) :
    ↥(w169090 k E) →ₗ[k] ↥(w165370 k F) :=
  LinearMap.codRestrict (w165370 k F) (LinearMap.pi fun _ : w877358 k F => (w169090 k E).subtype)
    fun h => w822692 (E.support.finite_toSet.subset fun P hP => by
      by_contra hE
      have w745764 : E P = 0 := by simpa using hE
      have := (hI k F E h).mp h.2 P
      rw [w745764, neg_zero] at this
      exact hP this)


private theorem w800503 (hR : w420554) (v : ↥(w165370 k F)) (P : w877358 k F) :
    ((w576189 hR v : ↥(w165370 k F)) : w877358 k F → F) P = w246273 P ((v : w877358 k F → F) P) :=
  rfl

private theorem w655362 (hM : w458836) (w512847 : w660009) (c : F) (v : ↥(w165370 k F))
    (P : w877358 k F) :
    ((w608277 hM w512847 c v : ↥(w165370 k F)) : w877358 k F → F) P = c * (v : w877358 k F → F) P :=
  rfl

private theorem w961256 (hR : w420554) :
    w119155 (0 : v211053 k F) ≤ (w389684 : Submodule k (w877358 k F → F)) :=
  Submodule.span_le.mpr fun _ hα P => (hR k F P _).mpr (by simpa using hα P)

private theorem w373574 (hR : w420554) :
    (w389684 : Submodule k (w877358 k F → F)) ≤ w165370 k F :=
  fun _ hα => w822692 (Set.finite_empty.subset fun P hP => hP ((hR k F P _).mp (hα P)))

private theorem w494531 (w512847 : w660009) (c : F) (P : w877358 k F) :
    w838224 k c P = max 0 (-(P.v121985 c)) := by
  unfold w838224
  refine v211053.w436091 _ ?_ P
  by_cases hc : c = 0
  · subst hc
    simp [w877358.v511322]
  · exact (w512847 k F c hc).subset fun Q hQ h => hQ (by simp [h])

private theorem w988589 (hI : w312677) (E : v211053 k F) {v : ↥(w165370 k F)}
    (w573381 : ∀ P : w877358 k F, P.v494659 (-(E P)) ((v : w877358 k F → F) P)) (hd : (v : w877358 k F → F) ∈ v930599 k F) :
    v ∈ LinearMap.range (w467200 hI E) := by
  obtain ⟨h, hh⟩ := w229919.mp hd
  have hL : h ∈ w169090 k E := (hI k F E h).mpr fun P => hh P ▸ w573381 P
  exact ⟨⟨h, hL⟩, Subtype.ext (funext fun P => (hh P).symm)⟩

private theorem w207993 (hM : w458836) (w512847 : w660009) (c : F) {v : ↥(w165370 k F)}
    (w573381 : (v : w877358 k F → F) ∈ v930599 k F) :
    ((w608277 hM w512847 c v : ↥(w165370 k F)) : w877358 k F → F) ∈ v930599 k F := by
  obtain ⟨h, hh⟩ := w229919.mp w573381
  exact w229919.mpr ⟨c * h, fun P => by rw [w655362, hh P]⟩

private theorem w992222 (hI : w312677) (hF : w246001) (hM : w458836) (hA : w290944)
    (hC : w620385) (hR : w420554) (w512847 : w660009) (c : F)
    (hQ : FiniteDimensional k (↥(w165370 k F) ⧸ ((w389684 : Submodule k (w877358 k F → F)).comap
      (w165370 k F).subtype ⊔ (v930599 k F).comap (w165370 k F).subtype))) :
    ∃ W : Submodule k ↥(w165370 k F), FiniteDimensional k W ∧
      ∀ a ∈ (w389684 : Submodule k (w877358 k F → F)).comap (w165370 k F).subtype,
        w608277 hM w512847 c a ∈ (w389684 : Submodule k (w877358 k F → F)).comap (w165370 k F).subtype ⊔ W := by
  have hE : ∀ P, w838224 k c P = max 0 (-(P.v121985 c)) := w494531 w512847 c
  let X := (w598425 hM hA hC (w838224 k c)).comap (w165370 k F).subtype
  have w611673 : (w389684 : Submodule k (w877358 k F → F)).comap (w165370 k F).subtype ≤ X := by
    intro v w573381
    have hv' : ∀ P : w877358 k F, (v : w877358 k F → F) P ∈ P.R := w573381
    show ∀ P : w877358 k F, P.v494659 (-(w838224 k c P)) ((v : w877358 k F → F) P)
    intro P
    exact P.w826404 (by rw [hE]; exact neg_nonpos.mpr (le_max_left _ _)) ((hR k F P _).mp (hv' P))
  have := hF k F (w838224 k c)
  have hXB : FiniteDimensional k ↥(X ⊓ (v930599 k F).comap (w165370 k F).subtype) :=
    Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (w467200 hI (w838224 k c)))
      fun v w573381 => w988589 hI _ w573381.1 w573381.2
  obtain ⟨W, hW, w300802⟩ := w375154 _ _ X w611673 hQ hXB
  refine ⟨W, hW, fun a ha => w300802 ?_⟩
  have ha' : ∀ P : w877358 k F, (a : w877358 k F → F) P ∈ P.R := ha
  show ∀ P : w877358 k F, P.v494659 (-(w838224 k c P)) (c * (a : w877358 k F → F) P)
  intro P
  have h := P.w058150 hM (Or.inr le_rfl : P.v494659 (P.v121985 c) c) ((hR k F P _).mp (ha' P))
  refine P.w826404 ?_ h
  rw [hE]
  have := le_max_right 0 (-(P.v121985 c))
  omega

private noncomputable def w898584 (P : w877358 k F) (f g : F) : F →ₗ[k] F :=
  w246273 P ∘ₗ LinearMap.mulLeft k f ∘ₗ w246273 P ∘ₗ LinearMap.mulLeft k g -
    w246273 P ∘ₗ LinearMap.mulLeft k g ∘ₗ w246273 P ∘ₗ LinearMap.mulLeft k f

omit [w030724 k F] in
private theorem w033117 (P : w877358 k F) (f g u : F) : w898584 P f g u ∈ P.R := by
  simp only [w898584, LinearMap.sub_apply, LinearMap.comp_apply]
  exact sub_mem (w493009 P _) (w493009 P _)

omit [w030724 k F] in
private theorem w261600 (P : w877358 k F) {f g u : F} (hf : f ∈ P.R) (hg : g ∈ P.R)
    (hu : u ∈ P.R) : w898584 P f g u = 0 := by
  simp only [w898584, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [w770879 P (mul_mem hg hu), w770879 P (mul_mem hf (mul_mem hg hu)),
    w770879 P (mul_mem hf hu), w770879 P (mul_mem hg (mul_mem hf hu))]
  ring

omit [w030724 k F] in
private theorem w639832 (P : w877358 k F) {f g : F} (hf : f ∈ P.R) (hg : g ∈ P.R) :
    w898584 P f g * w898584 P f g = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, LinearMap.zero_apply]
  exact w261600 P hf hg (w033117 P f g v)

omit [w030724 k F] in
private theorem w314614 (hT : w264581) (φ : F →ₗ[k] F) (h : φ * φ = 0) :
    w938062 φ = 0 := by
  have w462571 : ∀ v, (φ ^ 2) v ∈ (⊥ : Submodule k F) := fun v => by simp [pow_two, h]
  have hinv : ∀ v ∈ (⊥ : Submodule k F), φ v ∈ (⊥ : Submodule k F) := fun v w573381 => by
    rw [Submodule.mem_bot] at w573381 ⊢
    rw [w573381, map_zero]
  rw [(hT k F φ ⊥ 2 hinv inferInstance w462571).2, Subsingleton.elim (φ.restrict hinv) 0, map_zero]

end w198344

theorem w727321 : w660009 → w553109 := by
  intro w512847 hV hL hT w181890 _ hI hF hM hA hC hR _ _ _ k F _ _ _ _ Φ f
  let A : Submodule k ↥(w165370 k F) :=
    (w389684 : Submodule k (w877358 k F → F)).comap (w165370 k F).subtype
  let B : Submodule k ↥(w165370 k F) := (v930599 k F).comap (w165370 k F).subtype
  let π := w576189 (k := k) (F := F) hR
  let mF := w608277 (k := k) hM w512847 f
  let w125775 := w608277 (k := k) hM w512847 Φ.x
  have w793743 : ∀ v, π v ∈ A := fun v P => w493009 P _
  have w063864 : ∀ v ∈ A, π v = v := fun v w573381 => Subtype.ext (funext fun P => w770879 P (w573381 P))
  have := hF k F 0
  have hAB : FiniteDimensional k ↥(A ⊓ B) :=
    Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (w467200 hI (0 : v211053 k F)))
      fun v w573381 => w988589 hI _ (fun P => by simpa using (hR k F P _).mp (w573381.1 P)) w573381.2
  obtain ⟨γ, hγ⟩ := w181890 k F
  have w769255 := (hγ 0).1
  have hle : Submodule.comap (w165370 k F).subtype (w119155 (0 : v211053 k F) ⊔ v930599 k F) ≤ A ⊔ B := by
    intro v w573381
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp w573381
    have ha' : a ∈ (w389684 : Submodule k (w877358 k F → F)) := w961256 hR ha
    have w772803 : a ∈ w165370 k F := w373574 hR ha'
    have w203463 : b ∈ w165370 k F := by
      have hb' : b = (v : w877358 k F → F) - a := eq_sub_of_add_eq' hab
      rw [hb']
      exact sub_mem v.2 w772803
    exact Submodule.mem_sup.mpr ⟨⟨a, w772803⟩, ha', ⟨b, w203463⟩, hb, Subtype.ext hab⟩
  have hQ : FiniteDimensional k (↥(w165370 k F) ⧸ (A ⊔ B)) :=
    Module.Finite.of_surjective (Submodule.mapQ _ (A ⊔ B) LinearMap.id fun v w573381 => hle w573381)
      fun y => Submodule.Quotient.induction_on _ y fun x => ⟨Submodule.Quotient.mk x, rfl⟩
  have hcomm : mF ∘ₗ w125775 = w125775 ∘ₗ mF := LinearMap.ext fun v => Subtype.ext (funext fun P => by
    simp only [LinearMap.comp_apply]
    rw [w655362, w655362, w655362, w655362]
    ring)
  obtain ⟨-, w307406⟩ := hV k ↥(w165370 k F) A B π mF w125775 w793743 w063864 hAB hQ
    (fun _ w573381 => w207993 hM w512847 f w573381) (fun _ w573381 => w207993 hM w512847 Φ.x w573381) hcomm
    (w992222 hI hF hM hA hC hR w512847 f hQ) (w992222 hI hF hM hA hC hR w512847 Φ.x hQ)
  have w190810 : ∀ v P, ((π ∘ₗ mF ∘ₗ π ∘ₗ w125775 - π ∘ₗ w125775 ∘ₗ π ∘ₗ mF) v : w877358 k F → F) P =
      w898584 P f Φ.x ((v : w877358 k F → F) P) := fun _ _ => rfl
  have hfin := (w231333 (k := k) w512847 f).union (w231333 (k := k) w512847 Φ.x)
  have hnS : ∀ P ∉ hfin.toFinset, f ∈ P.R ∧ Φ.x ∈ P.R := fun P hP => by
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hP
    exact ⟨(hR k F P f).mpr hP.1, (hR k F P _).mpr hP.2⟩
  have hres : ∀ P, w938062 (w898584 P f Φ.x) = Φ.v163401 P f := fun P => by
    have h := (hL k F Φ P f Φ.x (w246273 P) (w493009 P) fun _ w573381 => w770879 P w573381).2
    rw [Φ.hD, mul_one] at h
    exact h
  obtain ⟨-, hsum⟩ := w278073 hT _ (fun P => w898584 P f Φ.x) w190810 hfin.toFinset
    (fun P hP => w639832 P (hnS P hP).1 (hnS P hP).2)
    (fun P _ => (hL k F Φ P f Φ.x (w246273 P) (w493009 P) fun _ w573381 => w770879 P w573381).1)
  refine ⟨hfin.toFinset, fun P hP => ?_, ?_⟩
  · rw [← hres P]
    exact w314614 hT _ (w639832 P (hnS P hP).1 (hnS P hP).2)
  · calc ∑ P ∈ hfin.toFinset, Φ.v163401 P f
        = ∑ P ∈ hfin.toFinset, w938062 (w898584 P f Φ.x) :=
          (Finset.sum_congr rfl fun P _ => hres P).symm
      _ = w938062 (π ∘ₗ mF ∘ₗ π ∘ₗ w125775 - π ∘ₗ w125775 ∘ₗ π ∘ₗ mF) := hsum.symm
      _ = 0 := w307406

end w439130.w902588

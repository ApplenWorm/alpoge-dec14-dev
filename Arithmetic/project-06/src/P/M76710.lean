import P.M34782

open w357961 w357961.w322504 w357961.v747052 w439130.w873140.w679651
open w357961.w560388.w779380 (w646443 w420888 v834982)
open w357961.w560388.w846893 (v174850 v973332 v129527 w935783 w502878)

noncomputable section
namespace w439130.w873140

section w507421
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  (Z : w404550 p dep) (h : ℕ)
variable [Fintype ι]

omit [DecidableEq ι] [Fintype ι] in
private theorem w782150 {V : Type} [AddCommGroup V] (wt : v973332 dep → V) (a : v174850 dep) :
    Finsupp.weight (fun β => -wt β) a = -Finsupp.weight wt a := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem w137794 {V : Type} [AddCommGroup V] (wt : v973332 dep → V)
    (S : Finset (v973332 dep)) (t : v973332 dep → ℕ) :
    w281522 (fun β => -wt β) S t = -w281522 wt S t := by
  simp [w281522]

omit [Fact p.Prime] [Fintype ι] in
private theorem w181460 (a : v174850 dep) (l : ι) :
    Finsupp.weight (w629505 p) a l = w935783 p (w502878 {l}) a := by
  simp [Finsupp.weight_apply, Finsupp.sum, w629505, w935783, Finset.sum_apply]

omit [Fact p.Prime] in
private theorem w032028 (t : v973332 dep → ℕ) (l : ι) :
    w281522 (w629505 p) ∅ t l = ∑ β ∈ v834982 dep {l}, w614340 p t β := by
  simp only [w281522, Finset.compl_empty, Finset.sum_apply, Pi.smul_apply, w629505, v834982,
    Finset.sum_filter, w614340, w502878]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> simp [div_eq_mul_inv]

omit [Fintype ι] in
private theorem w790167 {β : v973332 dep} {s : v174850 dep} (hs : s ∈ (Z.r β).support) :
    Finsupp.weight (w629505 p) s = w629505 p β := by
  funext l
  rw [w181460]
  have hb := (Z.w734052 β s hs).2
  simp only [w935783, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply] at hb ⊢
  rw [w629505, div_eq_mul_one_div, ← hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [((Z.w734052 β s hs).1 γ hγ).1, nsmul_eq_mul, nsmul_eq_mul]
  ring

omit [Fact p.Prime] [Fintype ι] in
private theorem w964687 (β : v973332 dep) : 0 ≤ w629505 p β := fun l =>
  div_nonneg (by unfold w502878; split_ifs <;> norm_num) (by positivity)

omit [Fact p.Prime] [Fintype ι] in
private theorem w892855 (a : v174850 dep) : 0 ≤ Finsupp.weight (w629505 p) a :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (w964687 β) _

omit [Fact p.Prime] in
private theorem w883595 (S : Finset (v973332 dep)) (t : v973332 dep → ℕ) :
    0 ≤ w281522 (w629505 p) S t :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (w964687 β) _

omit [Fact p.Prime] [Fintype ι] in
private theorem w178305 (a : v174850 dep) (l : ι) : w935783 p (w502878 {l}) a ≤ w935783 p 1 a := by
  simp only [w935783, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun β _ => ?_
  gcongr
  unfold w502878; split_ifs <;> simp

private theorem w430955 (a : v174850 dep) (t : v973332 dep → ℕ)
    (w713276 : (w173951 Z h).coeff a * Z.G.π t ≠ 0) (l : ι) :
    w935783 p (w502878 {l}) a = ∑ β ∈ v834982 dep {l}, w614340 p t β := by
  obtain ⟨t', ht'⟩ : ∃ t', Z.G.π t' * (w173951 Z h).coeff a * Z.G.π t ≠ 0 := by
    by_contra w264725
    exact w713276 (w523729 Z.G fun t' => not_not.1 fun h' => w264725 ⟨t', h'⟩)
  have h₁ := w957145 Z h (w629505 p)
    (fun β s hs => (w790167 Z hs).ge) a t t' ht'
  have h₂ := w957145 Z h (fun β => -w629505 p β)
    (fun β s hs => by rw [w782150, w790167 Z hs]) a t t' ht'
  rw [w657731, add_zero, add_zero] at h₁ h₂
  rw [w137794, w782150, neg_le_neg_iff] at h₂
  rw [← w181460, ← w032028]
  exact congrFun (le_antisymm h₂ h₁) l

private theorem w248574 (β : v973332 dep) (a : v174850 dep) (ha : w935783 p 1 a ≤ h) :
    (w173951 Z h).coeff a * Z.ϱ (MvPolynomial.X β) =
      if a β = 0 then 0 else (w173951 Z h).coeff (a - Finsupp.single β 1) := by
  classical
  obtain ⟨l₁, l₂, hL⟩ := List.append_of_mem (w763782 β)
  have hnd : (l₁ ++ β :: l₂).Nodup := hL ▸ w847559
  have w078566 : (l₁ ++ β :: l₂).Pairwise fun a b => a.1.2 ≤ b.1.2 := hL ▸ w631366
  have w005494 := (List.perm_middle.nodup_iff).1 hnd
  rw [List.nodup_cons, List.mem_append, not_or] at w005494
  have hdisj := List.disjoint_of_nodup_append w005494.2
  have hl₂ : l₂.Nodup := w005494.2.sublist (List.sublist_append_right l₁ l₂)
  rw [List.pairwise_append, List.pairwise_cons] at w078566
  have w388534 : ∀ j ∈ l₁, j.1.2 ≤ β.1.2 := fun j hj => w078566.2.2 j hj β (by simp)
  set T := w983125 p h β
  set F := w192256 Z h
  have hcomm : Commute (v967958 Z F l₁) (w545428 Z (Z.ϱ (MvPolynomial.X β))) :=
    w013372 Z _ _ l₁ fun j hj =>
      w659241 Z h (fun e => w005494.1.1 (e ▸ hj)) (w388534 j hj)
  have w137697 : w173951 Z h * w545428 Z (Z.ϱ (MvPolynomial.X β)) =
      w688339 Z β * w173951 Z h - v967958 Z F l₂ *
        ((w688339 Z β - w545428 Z (w945806 Z β)) ^ (T + 1) *
          (w545428 Z (slice Z β T) * v967958 Z F l₁)) := by
    have w728137 : w173951 Z h = v967958 Z F l₂ * F β * v967958 Z F l₁ := by
      rw [w173951, hL, w544868]; rfl
    rw [w728137, mul_assoc, hcomm.eq, ← mul_assoc, mul_assoc (v967958 Z F l₂), w589669,
      mul_sub, sub_mul, ← mul_assoc (v967958 Z F l₂) (w688339 Z β),
      ← (w416661 Z β _).eq]
    simp only [mul_assoc]
    rfl
  have hE : (v967958 Z F l₂ * ((w688339 Z β - w545428 Z (w945806 Z β)) ^ (T + 1) *
      (w545428 Z (slice Z β T) * v967958 Z F l₁))).coeff a = 0 := by
    refine w045669 Z.G fun t t' => not_not.1 fun w713276 => ?_
    set S' := insert β l₁.toFinset
    have w446230 : ∀ γ ∈ l₁.toFinset, γ.1.2 ≤ β.1.2 := fun γ hγ => w388534 γ (by simpa using hγ)
    have hd := fun s hs => w000074 Z w446230 (β := β) (s := s) hs
    have hA := (w332578 Z (w629505 p) β S').v121055
      (w943524 Z (w629505 p) hd fun s hs => (w790167 Z hs).ge)
    have hG := w748089 (G := Z.G) (w892855 (p := p))
      (w883595 (p := p) S') (w545428 Z (slice Z β T) * v967958 Z F l₁)
    have hL₂ := w438947 Z (w629505 p) F
      (fun γ _ hγ hS => w766066 Z h _ (fun s hs => (w790167 Z hs).ge)
        hγ hS) l₂ S' hl₂
      (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [w005494.1.2 hγ, hdisj (by simpa using hmem) hγ])
      w078566.2.1.2 (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [w078566.2.1.1 b hb, w078566.2.2 γ (by simpa using hγ) b (by simp [hb])])
    have key := (hL₂.mul ((hA.pow (T + 1)).mul hG)) a t t' w713276
    have hU : S' ∪ l₂.toFinset = Finset.univ := by
      ext γ
      have := w763782 γ
      rw [hL] at this
      simp only [List.mem_append, List.mem_cons] at this
      simp only [S', Finset.mem_union, Finset.mem_insert, List.mem_toFinset, Finset.mem_univ,
        iff_true]
      tauto
    rw [hU, w657731] at key
    simp only [zero_add, add_zero] at key
    have hl := key β.1.1
    rw [Pi.smul_apply, w181460, w629505] at hl
    have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 :=
      pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
    have w107972 : ((T + 1) • (w502878 {β.1.1} β.1.1 / (p : ℝ) ^ β.1.2) : ℝ) =
        h + 1 / (p : ℝ) ^ β.1.2 := by
      simp only [T, w983125, w502878, Finset.mem_singleton, ite_true, nsmul_eq_mul]
      push_cast
      field_simp
    rw [w107972] at hl
    have := (w178305 a β.1.1).trans ha
    have : (0 : ℝ) < 1 / (p : ℝ) ^ β.1.2 := by positivity
    linarith
  have hc := congrArg (fun F => AddMonoidAlgebra.coeff F a) w137697
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hE, sub_zero] at hc
  rw [w178729, AddMonoidAlgebra.coeff_mul_single_zero] at hc
  rw [hc, w688339]
  split_ifs with w645343
  · exact AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne _ _ fun d hd => by
      have := congrArg (fun f => f β) hd
      simp [w645343] at this
  · have hle : Finsupp.single β 1 ≤ a :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 w645343)
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (a - Finsupp.single β 1), one_mul]
    intro m' _
    rw [eq_tsub_iff_add_eq_of_le hle, add_comm]

omit [Fintype ι] in
private theorem w296494 {β : v973332 dep} {s : v174850 dep} (hs : s ∈ (Z.r β).support) :
    (1 : ℝ) + 1 ≤ Finsupp.weight (fun _ : v973332 dep => (1 : ℝ)) s := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 := pow_pos (by linarith) _
  have hle : w935783 p 1 s ≤
      Finsupp.weight (fun _ : v973332 dep => (1 : ℝ)) s / (p : ℝ) ^ (β.1.2 + 1) := by
    simp only [w935783, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, Pi.one_apply,
      nsmul_eq_mul, mul_one]
    refine Finset.sum_le_sum fun γ hγ => ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by linarith) (w881084 Z hs hγ))
  rw [(Z.w734052 β s hs).2, pow_succ, div_le_div_iff₀ hk (by positivity)] at hle
  nlinarith [mul_le_mul_of_nonneg_right hp hk.le]

private theorem w815061 (t : v973332 dep → ℕ) :
    w281522 (fun _ : v973332 dep => (1 : ℝ)) ∅ t = ∑ β, (t β : ℝ) := by
  simp [w281522]

private theorem w363893 :
    w020247 Z.G (fun _ : v973332 dep => (1 : ℝ)) (w281522 (fun _ => (1 : ℝ)) ∅)
      (w281522 (fun _ => (1 : ℝ)) Finset.univ)
      (w173951 Z h - v967958 Z (w524900 Z h) (v208223 dep)) 1 := by
  have h₁ : ∀ β, ∀ s ∈ (Z.r β).support,
      (1 : ℝ) ≤ Finsupp.weight (fun _ : v973332 dep => (1 : ℝ)) s :=
    fun β s hs => le_trans (by norm_num) (w296494 Z hs)
  have := w946442 Z (fun _ => (1 : ℝ)) (w192256 Z h) (w524900 Z h)
    (fun β _ hβ hS => w766066 Z h _ (h₁ β) hβ hS)
    (fun β _ hβ _ => w965347 Z h _ β hβ)
    (fun β _ hβ hS => w652229 Z h _ zero_le_one
      (fun s hs => w296494 Z hs) hβ hS)
    (v208223 dep) ∅ w847559 (by simp) w631366 (by simp)
  rwa [Finset.empty_union, w137970] at this

omit [DecidableEq ι] in
private theorem w987816 (u : v973332 dep → ℕ) :
    w383236 (v208223 dep) u = Finsupp.equivFunOnFinite.symm u := by
  classical
  rw [w383236, ← List.sum_toFinset _ w847559, w137970,
    Finsupp.equivFunOnFinite_symm_eq_sum]

private theorem w874617 {a u : v973332 dep → ℕ} (hu : ∀ β, u β ≤ w983125 p h β)
    (hau : ∑ β, a β ≤ ∑ β, u β) :
    (w173951 Z h).coeff (Finsupp.equivFunOnFinite.symm a) * Z.G.π u =
      if a = u then w503104 Z (v208223 dep) (fun β => w983125 p h β - u β) * Z.G.π u
      else 0 := by
  classical
  have hD : (w173951 Z h - v967958 Z (w524900 Z h) (v208223 dep)).coeff
      (Finsupp.equivFunOnFinite.symm a) * Z.G.π u = 0 := by
    refine w523729 Z.G fun t' => not_not.1 fun w713276 => ?_
    have key := w363893 Z h _ u t' w713276
    rw [w657731, add_zero, Finsupp.weight_eq_sum, w815061] at key
    simp only [Finsupp.coe_equivFunOnFinite_symm, nsmul_eq_mul, mul_one] at key
    have : (∑ β, (a β : ℝ)) ≤ ∑ β, (u β : ℝ) := by exact_mod_cast hau
    linarith
  rw [← add_sub_cancel (v967958 Z (w524900 Z h) (v208223 dep)) (w173951 Z h),
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, hD, add_zero,
    ← AddMonoidAlgebra.coeff_mul_single_zero, ← w178729,
    w486976 Z h u _ w847559, ite_eq_left (fun β _ => hu β),
    w178729, AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, w987816]
  by_cases hua : a = u
  · subst hua; simp
  · rw [ite_eq_right (fun e => hua (Finsupp.equivFunOnFinite.symm.injective e).symm),
      ite_eq_right hua]

private theorem w937771 :
    Z.kernel h = Sub.w884235 (w503104 Z (v208223 dep) (w983125 p h)) ⊥ := by
  rw [w478788 Z w154928]; rfl

private theorem w461091 : Z.G.v897839 (Z.kernel h) := by
  obtain ⟨δ, hδ⟩ := w460811 Z (v208223 dep) (w983125 p h)
  rw [w937771]
  exact Z.G.w605820 (φ := fun i => i + δ) hδ

omit [DecidableEq ι] [Fintype ι] in
private theorem w272064 {t : v973332 dep → ℕ} (ht : ∀ β, w614340 p t β ≤ h) (β : v973332 dep) :
    t β ≤ w983125 p h β := by
  have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have := ht β
  rw [w614340, div_le_iff₀ hk] at this
  rw [w983125]
  exact_mod_cast (by linarith : (t β : ℝ) ≤ (p : ℝ) ^ β.1.2 * h)

private theorem w031285 (F : Finset (v973332 dep → ℕ)) :
    (∀ t ∈ F, ∀ β, t β ≤ w983125 p h β) → ∀ S : Z.N.Sub Unit, S ≤ Z.G.v121055 ↑F →
    (∀ t ∈ F, S.v945542 ((w173951 Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) →
    w553964 S ≤ ∑ t ∈ F, w553964 (Z.kernel h ⊓ Z.G.v121055 {t}) := by
  classical
  refine Finset.induction_on_min_value (fun t => ∑ β, t β) F ?_ ?_
  · intro _ S hS _
    rw [Finset.coe_empty, Z.G.v538152, le_bot_iff] at hS
    rw [hS, w629957, Finset.sum_empty]
  intro a s ha w159613 ih w046396 S hS w225853
  set x := (w173951 Z h).coeff (Finsupp.equivFunOnFinite.symm a)
  have w627888 : Z.G.v780494 ↑(insert a s) = Z.G.π a + Z.G.v780494 ↑s := by
    rw [Finset.coe_insert, Set.insert_eq, Z.G.w513361 (by simpa using ha), Z.G.w861796]
  have hxs : x * Z.G.v780494 ↑s = 0 := by
    rw [w929740, Finset.mul_sum]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [w874617 Z h (w046396 u (Finset.mem_insert_of_mem hu)) (w159613 u hu),
      ite_eq_right fun (e : a = u) => ha (e ▸ hu)]
  have hxa : x * Z.G.π a =
      w503104 Z (v208223 dep) (fun β => w983125 p h β - a β) * Z.G.π a := by
    rw [w874617 Z h (w046396 a (Finset.mem_insert_self a s)) le_rfl, ite_eq_left rfl]
  have hsplit : w503104 Z (v208223 dep) (w983125 p h) = w503104 Z (v208223 dep) a *
      w503104 Z (v208223 dep) (fun β => w983125 p h β - a β) := by
    rw [← w544039]
    congr 1
    funext β
    simp [Nat.add_sub_cancel' (w046396 a (Finset.mem_insert_self a s) β)]
  have w825371 : w503104 Z (v208223 dep) (w983125 p h) * Z.G.π a =
      w503104 Z (v208223 dep) a * (x * Z.G.v780494 ↑(insert a s)) := by
    rw [w627888, mul_add, hxs, add_zero, hxa, hsplit, mul_assoc]
  have hfix : ∀ y ∈ S.1, ∀ i, (Z.G.v780494 ↑(insert a s)).1 (y i) = y i :=
    fun y hy => (w648153 Z.G).1 (hS hy)
  have w579418 : ∀ y ∈ S.1, ∀ i, x.1 (y i) = 0 := fun y hy i => by
    have hmem : (fun i => x.1 (y i)) ∈ (S.v945542 x).1 := ⟨y, hy, rfl⟩
    rw [w225853 a (Finset.mem_insert_self a s), w113229] at hmem
    exact congrFun hmem i
  rw [Finset.sum_insert ha, w193360 (Z.G.π a) S]
  refine add_le_add (w367611.monotone (le_inf ?_ ?_))
    (ih (fun t ht => w046396 t (Finset.mem_insert_of_mem ht)) _ ?_ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [w937771, Sub.w100211, w113229]
    funext i
    change (w503104 Z (v208223 dep) (w983125 p h)).1 ((Z.G.π a).1 (y i)) = 0
    rw [← w252280, w825371, w252280, w252280, hfix y hy i, w579418 y hy i, map_zero]
  · rw [w420888.v121055, Z.G.w861796]
    exact (Sub.w702029 _).monotone_l le_top
  · rintro y ⟨hyS, hyk⟩
    rw [w648153]
    intro i
    have h₁ := hfix y hyS i
    have h₂ : (Z.G.π a).1 (y i) = 0 := congrFun (w113229.1 (Sub.w100211.1 hyk)) i
    rw [w627888] at h₁
    change (Z.G.π a).1 (y i) + (Z.G.v780494 ↑s).1 (y i) = y i at h₁
    rwa [h₂, zero_add] at h₁
  · intro t ht
    exact le_bot_iff.1 (((Sub.w702029 _).monotone_l inf_le_left).trans
      (w225853 t (Finset.mem_insert_of_mem ht)).le)

private theorem w689765 (H : Set (v973332 dep → ℕ)) (S : Z.N.Sub Unit)
    (hH : ∀ t ∈ H, ∀ β, w614340 p t β ≤ h) (hS : S ≤ Z.G.v121055 H)
    (w225853 : ∀ t ∈ H, S.v945542 ((w173951 Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) :
    w553964 S ≤ w553964 (Z.G.v121055 H ⊓ Z.kernel h) := by
  classical
  set F := (Fintype.piFinset fun β => Finset.range (w983125 p h β + 1)).filter (· ∈ H)
  have hF : (↑F : Set (v973332 dep → ℕ)) = H := by
    ext t
    simp only [F, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun h' => h'.2, fun ht => ⟨fun β => Nat.lt_succ_of_le (w272064 h (hH t ht) β), ht⟩⟩
  have w046396 : ∀ t ∈ F, ∀ β, t β ≤ w983125 p h β := fun t ht β =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 ht).1 β))
  rw [← hF] at hS w225853 ⊢
  have hU : (⋃ t ∈ F, ({t} : Set (v973332 dep → ℕ))) = ↑F := by ext; simp
  calc w553964 S ≤ ∑ t ∈ F, w553964 (Z.kernel h ⊓ Z.G.v121055 {t}) := w031285 Z h F w046396 S hS w225853
    _ = w553964 (Z.kernel h ⊓ Z.G.v121055 ↑F) := by
      rw [← hU, (w461091 Z h).w475361 F (fun t => {t})
        (fun a _ b _ hab => Set.disjoint_singleton.2 hab)]
    _ = w553964 (Z.G.v121055 ↑F ⊓ Z.kernel h) := by rw [inf_comm]
end w507421

theorem w295783 : w239211 := fun _ _ _ _ _ _ Z h =>
  ⟨{ π := (w173951 Z h).coeff
     degree := w430955 Z h
     linear := w248574 Z h
     short := w689765 Z h }⟩

end w439130.w873140

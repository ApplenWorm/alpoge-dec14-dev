import P.M56085
import P.M90873

set_option autoImplicit false
noncomputable section
namespace w803620.w411417
open IntermediateField GT w955610 Submodule Set Filter
open w740347.w196953 (w196953 w033648 w727035 w452652 w398963 w878349 w199037)
open w740347.w821864 (w682062 w696482 v035323 w537204 w595857)
open w740347.w821864.w961996 (w360410 w499298 w485818 w606341 w364730 w285060)
open w803620.w230280 (w510753 v099498 w863920 w964449 w841755 w191726 v040221 nz w583709 w277002 w747348)
open w848704 (w687479)
section
variable {K : Type} [Field K] {W : ValuationSubring K}
theorem w569985 {a : K} (m : a ∈ W) (m' : a⁻¹ ∈ W) : w398963 W a⁻¹ = (w398963 W a)⁻¹ := by
  by_cases z : a = 0
  · rw [z, inv_zero, w360410, inv_zero]
  · exact eq_inv_of_mul_eq_one_right (by rw [← w485818 m m', mul_inv_cancel₀ z, w499298])
theorem w878372 {a b : K} (w845128 : a ∈ W) (m : b ∈ W) (m' : b⁻¹ ∈ W) : w398963 W (a / b) = w398963 W a / w398963 W b := by
  rw [div_eq_mul_inv, w485818 w845128 m', w569985 m m', div_eq_mul_inv]
theorem w376406 {a b : K} (w845128 : a ∈ W) (m' : b⁻¹ ∈ W) : a / b ∈ W := by
  rw [div_eq_mul_inv]; exact mul_mem w845128 m'
theorem w115812 {κ : Type} [Fintype κ] [DecidableEq κ] {D : κ → K → K} {D' : κ → w452652 W → w452652 W}
    (hD : ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (w398963 W a) = w398963 W (D i a)) {l : ℕ} {e : Fin l → K} {h : κ → K} (w470490 : ∀ j, e j ∈ W)
    (w005041 : ∀ c, h c ∈ W) (m768693 : (∏ c, h c)⁻¹ ∈ W) (w457948 : (Matrix.of fun a c => D a (h c)).det ∈ W) (m : ℕ) :
    w398963 W ((∏ j, e j) * ((Matrix.of fun a c => D a (h c)).det / ∏ c, h c) ^ m) =
      (∏ j, w398963 W (e j)) * ((Matrix.of fun a c => D' a (w398963 W (h c))).det / ∏ c, w398963 W (h c)) ^ m := by
  have q := w376406 w457948 m768693
  have e1 : (Matrix.of fun a c => D a (h c)).map (w398963 W) = Matrix.of fun a c => D' a (w398963 W (h c)) :=
    Matrix.ext fun a c => (hD a _ (w005041 c)).2.symm
  rw [w485818 (prod_mem fun j _ => w470490 j) (pow_mem q m), w606341 q, w878372 w457948 (prod_mem fun c _ => w005041 c) m768693, w364730 _ w470490, w364730 _ w005041,
    w964449 (Matrix.of fun a c => D a (h c)) fun a c => (hD a _ (w005041 c)).1, e1]
end
theorem w904844 {W : w696482 w687479} (hW : v035323 W) {K K' ι σ : Type} [Field K] [Algebra w687479 K] [w682062 w687479 K] [Field K'] [Algebra w687479 K'] [w682062 w687479 K']
    [Algebra K K'] [IsScalarTower w687479 K K'] [Finite ι] [Fintype σ] (x : ι → K') (u : K') {l : ℕ} (e : Fin l → K') (h : σ → K') (d : K')
    {P : MvPolynomial σ K} {γ : σ →₀ ℕ} {A B n : ℕ} (hγ : γ ∈ P.support)
    (m : u ^ A * (∏ j, e j) ^ B * (MvPolynomial.aeval h P / (d / u ^ n * ∏ a, h a ^ γ a)) ∈ v657442 K x ^ A) :
    ∀ᶠ p in w727035, ∀ [w878349 (W K p) (W K' p)], ∃ Q : MvPolynomial σ (w452652 (W K p)), γ ∈ Q.support ∧ Q.totalDegree < p ∧
      w398963 (W K' p) u ^ A * (∏ j, w398963 (W K' p) (e j)) ^ B * (w398963 (W K' p) u ^ n * MvPolynomial.aeval (w398963 (W K' p) ∘ h) Q /
        (w398963 (W K' p) d * ∏ a, w398963 (W K' p) (h a) ^ γ a)) ∈ v657442 (w452652 (W K p)) (w398963 (W K' p) ∘ x) ^ A := by
  have eq : MvPolynomial.aeval h P / (d / u ^ n * ∏ a, h a ^ γ a) = u ^ n * MvPolynomial.aeval h P / (d * ∏ a, h a ^ γ a) := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [eq] at m
  filter_upwards [(eventually_gt_atTop P.totalDegree).filter_mono (inf_le_left : w727035 ≤ atTop), w277002 hW K x A,
    nz hW (MvPolynomial.mem_support_iff.1 hγ), (eventually_all_finset P.support).2 fun s _ => hW.mem K (P.coeff s),
    eventually_all.2 fun i => hW.mem K' (h i), eventually_all.2 fun i => hW.mem K' (e i), hW.mem K' d, hW.mem K' u,
    hW.mem K' (MvPolynomial.aeval h P), hW.mem K' (d * ∏ a, h a ^ γ a)⁻¹] with p a b c f g w470490 w457948 mu w717005 m768693 _
  have f' : ∀ s, P.coeff s ∈ W K p := fun s => by
    by_cases h : s ∈ P.support
    · exact f s h
    · rw [MvPolynomial.notMem_support_iff.1 h]; exact zero_mem _
  obtain ⟨Q, w087246, w105579⟩ := v040221 (W' := W K' p) P f' (x := h) g
  have sub : Q.support ⊆ P.support := fun s hs => MvPolynomial.mem_support_iff.2 fun z =>
    MvPolynomial.mem_support_iff.1 hs (by rw [w087246, z, w360410])
  have dg : Q.totalDegree ≤ P.totalDegree := Finset.sup_mono (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) sub
  refine ⟨Q, MvPolynomial.mem_support_iff.2 fun z => c ((w087246 γ).symm.trans z), dg.trans_lt a, ?_⟩
  have w597002 : ∏ j, e j ∈ W K' p := prod_mem fun j _ => w470490 j
  have w883187 : ∏ a, h a ^ γ a ∈ W K' p := prod_mem fun a _ => pow_mem (g a) _
  have w239445 : w398963 (W K' p) (∏ a, h a ^ γ a) = ∏ a, w398963 (W K' p) (h a) ^ γ a := by
    rw [w364730 _ fun a => pow_mem (g a) (γ a)]
    exact Finset.prod_congr rfl fun a _ => w606341 (g a) _
  have := w841755 (W := W K p) (W' := W K' p) m
  rw [b, w485818 (mul_mem (pow_mem mu A) (pow_mem w597002 B)) (w376406 (mul_mem (pow_mem mu n) w717005) m768693), w485818 (pow_mem mu A) (pow_mem w597002 B),
    w878372 (mul_mem (pow_mem mu n) w717005) (mul_mem w457948 w883187) m768693, w485818 (pow_mem mu n) w717005, w485818 w457948 w883187, w239445, ← w105579, w606341 w597002 B, w364730 _ w470490] at this
  simp only [w606341 mu] at this
  exact this
theorem w609525 (w693814 : w803620.w121741) (w336763 : w803620.w811194) (w676138 : w803620.w846000) (rel : w803620.w243048) : w803620.w145044 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ w976298 ht hD _ _ W hW m hm n s hs hk hg
  have hR : v021549 w687479 R := v021549.trans w976298 hD.fg
  haveI := w510753 w976298
  haveI := w510753 hR
  obtain ⟨M, b, l, N, c, x, X, e, h, θ, ⟨a1, a2, a3⟩, top, w010263, c0, hθ, hl⟩ := w336763 Ω R hD.fg κ y D hD m hm n s hs hk hg
  obtain ⟨a, ha⟩ : ∃ a, a = l + 2 + N := ⟨_, rfl⟩
  refine ⟨M, a, c, x, θ, a1, top, w010263, by omega, c0, hθ, fun q d d0 K hK => ?_⟩
  choose w214124 w320677 w198598 o s0 w986635 w415444 using a2
  choose P γ A B hγ hP using fun i => hl i (d / X i ^ (m * (c * a + 1) * q)) (div_ne_zero d0 (pow_ne_zero _ (w214124 i)))
  obtain ⟨D₀, h₀⟩ := (w676138 w687479 Ω w976298 τ t ht).1.exists
  obtain ⟨D', h'⟩ := (w676138 w687479 R hR (τ ⊕ κ) _ (w398686 ht hD.tb)).1.exists
  have w121947 : ∀ i a, D' (.inr i) a = D i a := (rel w687479 Ω R (τ ⊕ κ) κ _ D' D .inr h' hD fun i hi => by
    rcases i with i | i
    · exact ⟨t i, rfl⟩
    · exact absurd ⟨i, rfl⟩ hi).1
  have f1 : (v657442 Ω (X ^ (l + 2))).FG := w346913 _
  have f2 : (span Ω {θ ^ a} * v657442 Ω s).FG := (fg_span_singleton _).mul (w346913 _)
  have le : w727035 ≤ atTop := inf_le_left
  unfold w449706 w820043
  filter_upwards [eventually_all.2 fun i => w904844 hW x (X i) (e i) (h i) d (hγ i) (hP i), (w537204 W hW w687479 Ω).1, (w537204 W hW w687479 R).1, w740347.w821864.w314287.w138166,
    (w595857 W hW Ω R).2 τ t D₀ (v099498 h₀), (w595857 W hW R R).2 _ _ D' (v099498 h'),
    (eventually_gt_atTop (m * (c * a + 1) * (m * q) + 1)).filter_mono le,
    eventually_all.2 fun i => (eventually_gt_atTop (m * (c * a + 1) * B i + 1)).filter_mono le,
    eventually_all.2 fun i => (eventually_ge_atTop (A i + m * (c * a + 1) * q)).filter_mono le,
    eventually_all.2 fun i => hW.mem R (x i), eventually_all.2 fun i => hW.mem R (s i), eventually_all.2 fun i => hW.mem R (s i)⁻¹,
    eventually_all.2 fun i => eventually_all.2 fun j => hW.mem R (e i j), eventually_all.2 fun i => eventually_all.2 fun j => hW.mem R (h i j),
    eventually_all.2 fun i => hW.mem R (∏ c, h i c)⁻¹, eventually_all.2 fun i => hW.mem R (Matrix.of fun a c => D a (h i c)).det,
    hW.mem R θ, hW.mem R d, nz hW d0, eventually_all.2 fun i => nz hW (w214124 i), eventually_all.2 fun i => nz hW (s0 i),
    w277002 hW Ω x (l + 2 + N), w747348 hW f1 x N, w277002 hW Ω (X ^ (l + 2)) 1, w277002 hW Ω s c, w747348 hW f2 x a,
    w747348 hW (fg_span_singleton (R := Ω) (θ ^ a)) s 1, w583709 hW Ω (θ ^ a)]
    with p hI w802905 w538570 pp w456038 w475049 w641148 w352908 w465553 w382937 ms w548480 w470490 w005041 w871717 w668042 w885046 w401937 d1 w778853 s1 c1 c2 w915672 w905775 w383179 w550517 w548892 _ C j J hC hp w513829
  obtain ⟨⟨_⟩, _, _⟩ := w802905
  obtain ⟨⟨_⟩, -⟩ := w538570
  obtain ⟨E₀, f₀, -⟩ := w456038
  obtain ⟨E, f, hE⟩ := w475049
  haveI : IsScalarTower (w452652 (W w687479 p)) (w452652 (W Ω p)) (w452652 (W R p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := w740347.w821864.w314287.w806458 _ c
    rw [← w285060, ← w285060, ← w285060, ← IsScalarTower.algebraMap_apply]
  have w337609 : w398963 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (w452652 (W Ω p)) (w452652 (W R p)) ∘ w398963 (W Ω p) ∘ t) (w398963 (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    · exact w285060 _
    · rfl
  rw [w337609] at f hC
  have hDE : ∀ i, ∀ g ∈ W R p, D i g ∈ W R p ∧ E (.inr i) (w398963 (W R p) g) = w398963 (W R p) (D i g) := fun i g m => by
    have := hE (.inr i) g m
    rw [w121947] at this
    exact this
  have w125775 : ∀ i, X i ∈ W R p := fun i => by
    obtain ⟨k, hk⟩ := w320677 i
    rw [← hk]
    exact w382937 k
  have rr : ∀ g ∈ range x, w398963 (W R p) g ∈ range (w398963 (W R p) ∘ x) := fun g ⟨k, hk⟩ => ⟨k, congrArg (w398963 (W R p)) hk⟩
  have w417174 : w398963 (W R p) ∘ (X ^ (l + 2)) = (w398963 (W R p) ∘ X) ^ (l + 2) := funext fun i => w606341 (w125775 i) _
  have w688658 : w199037 (W Ω p) (W R p) (v657442 Ω (X ^ (l + 2))) = v657442 (w452652 (W Ω p)) ((w398963 (W R p) ∘ X) ^ (l + 2)) := by
    rw [← w417174, ← pow_one (v657442 Ω (X ^ (l + 2))), w915672, pow_one]
  have w106743 : w199037 (W Ω p) (W R p) (span Ω {θ ^ a} * v657442 Ω s) = span (w452652 (W Ω p)) {w398963 (W R p) θ ^ a} * v657442 (w452652 (W Ω p)) (w398963 (W R p) ∘ s) := by
    rw [← pow_one (v657442 Ω s), w550517, pow_one, w548892, w606341 w885046]
  have w409583 : w098625 (k := w452652 (W Ω p)) (w398963 (W R p) ∘ y) (E <| .inr ·) (w398963 (W R p) ∘ x) m (w398963 (W R p) ∘ s) (w398963 (W R p) ∘ X)
      (fun i => w398963 (W R p) ∘ e i) (fun i => w398963 (W R p) ∘ h i) N := by
    refine ⟨?_, fun i => ⟨w778853 i, rr _ (w320677 i), fun j => ?_, o i, s1 i, fun j => ?_, ?_⟩, ?_⟩
    · have := image_mono (f := w398963 (W R p)) a1
      rwa [image_insert_eq, w499298, ← range_comp, ← range_comp] at this
    · have := rr _ (w198598 i j)
      rw [w485818 (w125775 i) (w470490 i j)] at this
      exact this
    · have := rr _ (w986635 i j)
      rw [w878372 (mul_mem (w125775 i) (ms j)) (ms _) (w548480 _), w485818 (w125775 i) (ms j)] at this
      exact this
    · exact (congrArg (w398963 (W R p)) (w415444 i)).trans (w115812 (D := (D ·)) (D' := (E <| .inr ·)) hDE (w470490 i) (w005041 i) (w871717 i) (w668042 i) m)
    · have := w191726 (W Ω p) (W R p) a3
      rwa [c1, c2, w688658] at this
  have w425588 : ∀ i, w398963 (W R p) θ * (w398963 (W R p) ∘ x) i ∈ v657442 (w452652 (W Ω p)) (w398963 (W R p) ∘ s) ^ c := fun i => by
    have := w841755 (W := W Ω p) (W' := W R p) (hθ i)
    rw [w905775, w485818 w885046 (w382937 i)] at this
    exact this
  have hj : m * q < j := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right (w641148.trans_eq hp))
  have hq : m * q ≤ a * j := hj.le.trans (Nat.le_mul_of_pos_left j (by omega))
  have hB : ∀ i, B i ≤ j := fun i => (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right ((w352908 i).trans_eq hp))).le
  beta_reduce
  rw [w383179, w106743]
  refine w863920 (w693814 p (w452652 (W w687479 p)) (w452652 (W Ω p)) (w452652 (W R p)) τ κ _ _ E₀ E C pp f₀ f hC M n b l N _ _ _ _ _ (w398963 _ θ) (w398963 _ d) m c a q j J
    w409583 w425588 d1 hm ha hp w513829 hq fun i => ?_) (mul_le_mul' le_rfl ((span_singleton_le_iff_mem _ _).2 ?_))
  · obtain ⟨Q, w087246, w105579, w358612⟩ := hI i
    exact ⟨Q, γ i, A i, B i, w087246, w105579, hB i, w465553 i, w358612⟩
  · rw [← w606341 w885046, ← w485818 (pow_mem w885046 _) w401937]
    exact w841755 hK
end w803620.w411417

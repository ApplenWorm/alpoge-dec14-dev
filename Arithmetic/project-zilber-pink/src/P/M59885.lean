import P.M47853
import P.M19077

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w536213
open MvPolynomial Filter Topology
open scoped Classical
variable {s a k r T T₀ x y : ℕ} {ζ : V s} {F : ℕ → ℕ} {ρ : ℝ} {𝒮 : Finset (MvPolynomial (Option (Fin r)) ℂ)}

theorem w823947 {X ι : Type} [TopologicalSpace X] [Fintype ι] {S : Set X} (c : IsPreconnected S) {g : ι → X → ℂ}
    (h : ∀ i, ContinuousOn (g i) S)
    (n : ∀ x ∈ S, ∀ y ∈ S, (Finset.univ.filter (g · x = 0)).card = (Finset.univ.filter (g · y = 0)).card) (i : ι) :
    (∀ x ∈ S, g i x = 0) ∨ ∀ x ∈ S, g i x ≠ 0 := by
  let _ : TopologicalSpace (Finset ι) := ⊥
  have : DiscreteTopology (Finset ι) := ⟨rfl⟩
  have k : ContinuousOn (fun x => Finset.univ.filter (g · x = 0)) S := fun x m => by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    have e : ∀ᶠ y in 𝓝[S] x, ∀ j, g j x ≠ 0 → g j y ≠ 0 := eventually_all.2 fun j => by
      by_cases z : g j x = 0
      · simp [z]
      · exact (Tendsto.eventually_ne (h j x m) z).mono fun _ p _ => p
    filter_upwards [e, self_mem_nhdsWithin] with y p q
    refine Finset.eq_of_subset_of_card_le (fun j l => ?_) (n x m y q).le
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, not_not.1 fun z => p j z (Finset.mem_filter.1 l).2⟩
  by_contra! H
  obtain ⟨⟨x, m, p⟩, y, m', q⟩ := H
  have e : Finset.univ.filter (g · y = 0) = Finset.univ.filter (g · x = 0) := c.constant k m' m
  exact p (Finset.mem_filter.1 (e.le (Finset.mem_filter.2 ⟨Finset.mem_univ i, q⟩))).2

theorem w020604 (o : w580223 ζ F) {j : ℕ} (p : x ≤ A j T) (l : j ≤ 9 := by decide) : x ≤ F^[1] T := p.trans ((w693945.w743159 l).trans (o.w779923.le T))
theorem v728589 (o : w580223 ζ F) (b : w524132 T) (p : x ≤ T) (q : y ≤ T) : x * y ≤ F^[1] T := w020604 o (w693945.v665522 b (j := 0) p q)
theorem v081207 (o : w580223 ζ F) (b : w524132 T) (p : x ≤ T) : x + 1 ≤ F^[1] T := w020604 o (w693945.ad b (j := 0) p (w693945.w220534 b (by norm_num)))

theorem v189870 (cmp : w720146) (o : w580223 ζ F) (b : w524132 T) {h : V a → V k} {β : V a → V r} (p : w014574 ζ T ρ h) (q : w014574 ζ T ρ β) (i : Fin k) :
    w014574 ζ (F^[4] T) ρ fun x => (Fin.cons (h x i) (β x) : V (r + 1)) := by
  have u := (cmp _ ζ F T o b _ _ _ _ p).2.2.2.1 _ _ q
  refine u.v382633 (le_trans (by have := i.2; omega) u.2.1) fun j => ?_
  induction j using Fin.cases with
  | zero => exact ⟨Fin.castAdd r i, fun x _ => by simp⟩
  | succ j => exact ⟨Fin.natAdd k j, fun x _ => by simp⟩

variable (𝒮) in
def w161820 (a : ℕ) (ψ : V a → V (r + 1)) : Prop := ∀ P ∈ 𝒮, (∀ x ∈ w544874 1000 a, (v892529 P (Fin.tail (ψ x))).eval (ψ x 0) = 0) ∨
  ∀ x ∈ w544874 1000 a, (v892529 P (Fin.tail (ψ x))).eval (ψ x 0) ≠ 0
variable (𝒮 ρ) in
def w452652 (β : V a → V r) (h : V a → V k) : Prop := ∀ P ∈ 𝒮, (∀ x ∈ w544874 ρ a, v892529 P (β x) = 0) ∨
  ((∀ x ∈ w544874 ρ a, ∀ Y, (v892529 P (β x)).eval Y = 0 → Y ∈ Set.range (h x)) ∧
    ∀ i, (∀ x ∈ w544874 ρ a, (v892529 P (β x)).eval (h x i) = 0) ∨ ∀ x ∈ w544874 ρ a, (v892529 P (β x)).eval (h x i) ≠ 0)

theorem w894445 (cmp : w720146) (fb : w811979) (o : w580223 ζ F) (b : w524132 T) {β : V a → V r} {h : V a → V k} (c : v476208 ζ T 1000 β) (l : w014574 ζ T 1000 h)
    (inj : ∀ x ∈ w544874 1000 a, Function.Injective (h x)) (H : w452652 1000 𝒮 β h) :
    w310941 ζ (F^[69] T) {p : V (r + 1) | Fin.tail p ∈ β '' w231743 a} (w161820 𝒮) := by
  have w747348 := o.w641148 b 60
  have w583709 := o.w641148 w747348 4
  have e : F^[4] (F^[4] (F^[60] T)) = F^[68] T := by rw [w875098, w875098]
  have w173384 := (fb _ ζ F T o b a k h l inj).push (R' := F^[68] T) (o.mono T (by omega)) subset_rfl
    (fun p => (Fin.cons (p 0) (β (Fin.tail p)) : V (r + 1))) (Q' := w161820 𝒮) fun a' ψ w488929 q _ _ _ => by
      have l1 := (cmp _ ζ F _ o w747348 _ _ _ _ (c.1.mono (o.le 60 T) le_rfl)).2.2.1 _ _ _ w488929.1.v440542 fun w m => (q w m).1
      have w079641 := v189870 cmp o w583709 (w488929.1.mono (o.le 4 _) le_rfl) l1 0
      rw [e] at w079641
      refine ⟨⟨w079641, fun w m => (w126790 (w079641.w464246 w m).differentiableAt).2 fun v z => ?_⟩, fun P hP => ?_⟩
      · refine (w126790 (w488929.1.w464246 w m).differentiableAt).1 (w488929.2 w m) v fun j => ?_
        have dt := (w488929.1.v440542.w464246 w m).differentiableAt
        have z' : fderiv ℂ (fun x => Fin.tail (ψ x)) w v = 0 := c.2 _ (q w m).1 (by
          rw [map_zero, ← ContinuousLinearMap.comp_apply, ← fderiv_comp w (c.1.w464246 _ (q w m).1).differentiableAt dt]
          exact funext fun i => (w334798 (l1.w464246 w m).differentiableAt v i).trans (z i.succ))
        induction j using Fin.cases with
        | zero => exact z 0
        | succ j => exact (w334798 dt v j).symm.trans (congrFun z' j)
      · simp only [Function.comp_apply, Fin.tail_cons, Fin.cons_zero]
        exact (H P hP).imp (fun z w m => by rw [z _ (q w m).1, Polynomial.eval_zero]) fun z w m u => (q w m).2 (z.1 _ (q w m).1 _ u)
  have sec : ∀ i, w310941 ζ (F^[68] T) ((fun x => (Fin.cons (h x i) (β x) : V (r + 1))) '' w231743 a) (w161820 𝒮) := fun i => by
    have w079641 := (v189870 cmp o b l c.1 i).mono (o.mono T (k := 68) (by omega)) le_rfl
    refine w310941.v122109 ⟨w079641, fun w m => (w126790 (w079641.w464246 w m).differentiableAt).2 fun v z =>
      (w126790 (c.1.w464246 w m).differentiableAt).1 (c.2 w m) v fun j => z j.succ⟩ (fun P hP => ?_) (le_trans (by norm_num) (o.w641148 b 68))
    simp only [Fin.tail_cons, Fin.cons_zero]
    exact (H P hP).elim (fun z => .inl fun w m => by rw [z w m, Polynomial.eval_zero]) fun z => z.2 i
  refine w310941.v021713 (ι := Option (Fin k)) (T := fun i => i.elim ((fun p : V (a + 1) => (Fin.cons (p 0) (β (Fin.tail p)) : V (r + 1))) ''
      {p | Fin.tail p ∈ w231743 a ∧ p 0 ∉ Set.range (h (Fin.tail p))}) fun i => (fun x => (Fin.cons (h x i) (β x) : V (r + 1))) '' w231743 a)
    (fun i => by cases i; exacts [w173384, sec _]) (o.mono T (by omega)) ?_ ?_
  · rw [Fintype.card_option, Fintype.card_fin]
    exact (v728589 o (o.w641148 b 68) ((v081207 o b l.2.1).trans (o.mono T (by omega))) le_rfl).trans_eq (w875098 F 1 68 T)
  · rintro p ⟨x, m, q⟩
    by_cases u : p 0 ∈ Set.range (h x)
    · obtain ⟨i, u⟩ := u
      exact ⟨some i, x, m, by simp only [u, q, Fin.cons_self_tail]⟩
    · exact ⟨none, Fin.cons (p 0) x, ⟨m, u⟩, by simp only [Fin.tail_cons, Fin.cons_zero, q, Fin.cons_self_tail]⟩

theorem w736291 (n : ℕ) (w : V a) : mono (Matrix.diagonal fun _ => n) w = w ^ n := funext fun j =>
  (Finset.prod_eq_single j (fun i _ e => by rw [Matrix.diagonal_apply_ne' _ e, pow_zero]) (by simp)).trans (by simp)

theorem v537254 (cmp : w720146) (ref : w689938) (ord : w453838) (w025910 : w057177) (fb : w811979) (o : w580223 ζ F) (b : w524132 T) {φ : V a → V r} (c : v476208 ζ T 1000 φ)
    (w249014 : T₀.factorial ≤ T) (cl : ∀ P ∈ 𝒮, ∀ p, (v892529 P p).natDegree ≠ 0 → pderiv none P ∈ 𝒮) (zp : ∀ 𝒬 ⊆ 𝒮, w417379 ζ T₀ (∏ P ∈ 𝒬, P))
    (w220534 : ∀ Q, w417379 ζ T₀ Q → ∀ x ∈ w544874 1000 a, ∀ x' ∈ w544874 1000 a, (v892529 Q (φ x)).degree = (v892529 Q (φ x')).degree ∧
      (v892529 Q (φ x)).roots.toFinset.card = (v892529 Q (φ x')).roots.toFinset.card) :
    w310941 ζ (F^[83] T) {p : V (r + 1) | Fin.tail p ∈ φ '' w231743 a} (w161820 𝒮) := by
  have w617143 : ∀ P ∈ 𝒮, w417379 ζ T₀ P := fun P m => by simpa using zp {P} (by simpa using m)
  have w674330 : (1 : V a) ∈ w231743 a := fun j => by simp
  have m1 : (1 : V a) ∈ w544874 1000 a := w952040 (by norm_num) w674330
  have w744651 : T₀ ≤ T := (Nat.self_le_factorial _).trans w249014
  have w067630 : (65536 : ℝ) ≤ T := by exact_mod_cast b
  obtain ⟨𝒬, w384668⟩ : ∃ 𝒬 : Finset _, 𝒬 = 𝒮.filter fun P => v892529 P (φ 1) ≠ 0 := ⟨_, rfl⟩
  have sub : 𝒬 ⊆ 𝒮 := w384668 ▸ Finset.filter_subset _ _
  have nz : ∀ P ∈ 𝒮, ∀ x ∈ w544874 1000 a, P ∈ 𝒬 ↔ v892529 P (φ x) ≠ 0 := fun P m x w382937 => by
    rw [w384668, Finset.mem_filter, and_iff_right m, Ne, Ne, ← Polynomial.degree_eq_bot, ← Polynomial.degree_eq_bot, (w220534 P (w617143 P m) 1 m1 x w382937).1]
  have w548667 : ∀ p, v892529 (∏ P ∈ 𝒬, P) p = ∏ P ∈ 𝒬, v892529 P p := fun p => map_prod (aeval _) _ _
  have w129769 := zp 𝒬 sub
  generalize ∏ P ∈ 𝒬, P = Q at w548667 w129769
  have w828684 : v892529 Q (φ 1) ≠ 0 := by rw [w548667]; exact Finset.prod_ne_zero_iff.2 fun P m => (nz P (sub m) 1 m1).1 m
  have w277076 : (v892529 Q (φ 1)).natDegree ≤ T₀ := (w749150 _ _).trans w129769.v957260
  have w122443 : (v892529 Q (φ 1)).roots.toFinset.card ≤ T := ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans (w277076.trans w744651)
  have w926911 := Polynomial.degree_eq_natDegree w828684
  generalize (v892529 Q (φ 1)).natDegree = d at w277076 w926911
  have w905124 : d.factorial ≤ T := (Nat.factorial_le w277076).trans w249014
  have r1 : (1 : ℝ) < 1 + 1 / T := lt_add_of_pos_right _ (by positivity)
  have w057762 : (1 + 1 / T : ℝ) ^ d.factorial ≤ 1000 := by
    refine (pow_le_pow_right₀ r1.le w905124).trans ((pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp (1 / T))) T).trans ?_)
    rw [← Real.exp_nat_mul, mul_one_div_cancel (by positivity)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  obtain ⟨h, w464246, hh⟩ := w025910 a d _ (1 + 1 / T) (fun x => v892529 Q (φ x)) (by positivity)
    (fun i x m => by
      simp only [w525832]
      exact w239122 (analyticAt_pi_iff.1 (c.1.w464246 x (w572777 w057762 m))) _)
    fun x m => ⟨(w220534 Q w129769 x (w572777 w057762 m) 1 m1).1.trans w926911, (w220534 Q w129769 x (w572777 w057762 m) 1 m1).2⟩
  have w125023 := (ord _ ζ F T o b a c.1.1).1 (Matrix.diagonal fun _ => d.factorial) (1 + 1 / T)
    (fun i j => by rw [Matrix.diagonal_apply]; split_ifs; exacts [w905124, T.zero_le])
    (by rw [Matrix.diagonal_map Nat.cast_zero, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 d.factorial_ne_zero)
  rw [funext (w736291 d.factorial)] at w125023
  have w629533 : Set.MapsTo (fun w : V a => w ^ d.factorial) (w544874 (1 + 1 / T) a) (w544874 1000 a) := fun w m j => ⟨pow_ne_zero _ (m j).1,
    ((norm_pow _ _).trans_lt (pow_lt_pow_left₀ (m j).2 (norm_nonneg _) d.factorial_ne_zero)).trans_le w057762⟩
  have w747348 := o.w641148 b 1
  have w623347 := o.w641148 w747348 4
  have w069654 := o.w641148 w623347 4
  have w383179 := c.comp w125023 w629533 ((cmp _ ζ F _ o w747348 _ _ _ _ (c.1.mono (o.le 1 T) le_rfl)).2.2.1 _ _ _ w125023.1 w629533)
  have w510753 : ∀ P ∈ 𝒬, ∀ w ∈ w544874 (1 + 1 / T) a, ∀ Y, (v892529 P (φ (w ^ d.factorial))).eval Y = 0 → Y ∈ Set.range (h w) := fun P m w w383109 Y z =>
    ((hh w w383109).2 Y).1 (by rw [w548667, Polynomial.eval_prod]; exact Finset.prod_eq_zero m z)
  have co : ∀ P ∈ 𝒬, ∀ i, (∀ w ∈ w544874 (1 + 1 / T) a, (v892529 P (φ (w ^ d.factorial))).eval (h w i) = 0) ∨
      ∀ w ∈ w544874 (1 + 1 / T) a, (v892529 P (φ (w ^ d.factorial))).eval (h w i) ≠ 0 := fun P m => by
    have e : ∀ w ∈ w544874 (1 + 1 / T) a, (Finset.univ.filter fun i => (v892529 P (φ (w ^ d.factorial))).eval (h w i) = 0).card =
        (v892529 P (φ (w ^ d.factorial))).roots.toFinset.card := fun w w383109 => by
      rw [← Finset.card_image_of_injective _ (hh w w383109).1]
      congr 1
      ext Y
      rw [Multiset.mem_toFinset, Polynomial.mem_roots ((nz P (sub m) _ (w629533 w383109)).1 m), Finset.mem_image]
      exact ⟨fun ⟨i, p, q⟩ => q ▸ (Finset.mem_filter.1 p).2, fun z => (w510753 P m w w383109 Y z).imp fun i q =>
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [q]; exact z⟩, q⟩⟩
    refine w823947 w121712 (g := fun i w => (v892529 P (φ (w ^ d.factorial))).eval (h w i)) (fun i w w383109 => ?_) fun w w383109 w' w429097 =>
      (e w w383109).trans ((w220534 P (w617143 P (sub m)) _ (w629533 w383109) _ (w629533 w429097)).2.trans (e w' w429097).symm)
    simp only [w768148]
    refine (w239122 (fun j => ?_) P).continuousAt.continuousWithinAt
    cases j
    exacts [analyticAt_pi_iff.1 (w464246 w w383109) i, analyticAt_pi_iff.1 (w383179.1.w464246 w w383109) _]
  have w942729 : ∀ i, ∃ P ∈ 𝒮, ∀ w ∈ w544874 (1 + 1 / T) a, (v892529 P (φ (w ^ d.factorial))).eval (h w i) = 0 ∧
      (v892529 P (φ (w ^ d.factorial))).derivative.eval (h w i) ≠ 0 := fun i => by
    have m0 : (1 : V a) ∈ w544874 (1 + 1 / T) a := w952040 r1 w674330
    have z := ((hh 1 m0).2 _).2 ⟨i, rfl⟩
    rw [w548667, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at z
    obtain ⟨P, m, w544947⟩ := (𝒬.filter fun P => (v892529 P (φ (1 ^ d.factorial))).eval (h 1 i) = 0).exists_min_image
      (fun P => (v892529 P (φ (1 ^ d.factorial))).natDegree) (z.imp fun _ => Finset.mem_filter.2)
    obtain ⟨m, z⟩ := Finset.mem_filter.1 m
    have d0 := (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root ((nz P (sub m) _ (w629533 m0)).1 m) z)).ne'
    have m' := (nz _ (cl P (sub m) _ d0) _ (w629533 m0)).2 fun e => d0 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero ((w528898 _ _).trans e))
    refine ⟨P, sub m, fun w w383109 => ⟨(co P m i).resolve_right (fun q => q 1 m0 z) w w383109, ?_⟩⟩
    rw [w528898]
    refine (co _ m' i).resolve_left (fun q => ?_) w w383109
    have := w544947 _ (Finset.mem_filter.2 ⟨m', q 1 m0⟩)
    rw [← w528898] at this
    exact this.not_gt (Polynomial.natDegree_derivative_lt d0)
  choose P w717005 hP using w942729
  have w801816 : T ≤ F^[4] (F^[1] T) := (o.le 1 T).trans (o.le 4 _)
  have w497427 := (cmp _ ζ F _ o w623347 _ _ _ _ w383179.1).2.2.2.2 _ (w122443.trans w801816) h P w464246 fun i => ⟨(w617143 _ (w717005 i)).mono (w744651.trans w801816), hP i⟩
  obtain ⟨N, hN, a', ψ, hψ, w511153⟩ := ref _ ζ F T o b a c.1.1
  have e : F^[69] (F^[4] (F^[4] (F^[4] (F^[1] T)))) = F^[82] T := by rw [w875098, w875098, w875098, w875098]
  refine w310941.v021713 (R := F^[82] T) (T := fun i => {p | Fin.tail p ∈ ((φ ∘ fun w => w ^ d.factorial) ∘ ψ i) '' w231743 (a' i)}) (fun i => ?_)
    (o.mono T (by omega)) ?_ ?_
  · obtain ⟨w488929, w054205, -⟩ := hψ i
    have w968083 := w488929.1.mono ((o.le 4 _).trans (o.le 4 _)) le_rfl
    rw [← e]
    refine w894445 cmp fb o (o.w641148 w069654 4) (w383179.comp w488929 w054205 ((cmp _ ζ F _ o w069654 _ _ _ _ (w383179.1.mono (o.le 4 _) le_rfl)).2.2.1 _ _ _ w968083 w054205))
      ((cmp _ ζ F _ o w069654 _ _ _ _ w497427).2.2.1 _ _ _ w968083 w054205) (fun x m => (hh _ (w054205 m)).1) fun P m => ?_
    by_cases q : P ∈ 𝒬
    · exact .inr ⟨fun x w382937 => w510753 P q _ (w054205 w382937), fun j => (co P q j).imp (fun z x w382937 => z _ (w054205 w382937)) fun z x w382937 => z _ (w054205 w382937)⟩
    · exact .inl fun x w382937 => not_not.1 fun z => q ((nz P m _ (w629533 (w054205 w382937))).2 z)
  · rw [Fintype.card_fin]
    exact (v728589 o (o.w641148 b 82) (hN.trans (o.mono T (by omega))) le_rfl).trans_eq (w875098 F 1 82 T)
  · rintro p ⟨x, m, q⟩
    choose w hw using fun j => IsAlgClosed.exists_pow_nat_eq (x j) d.factorial_pos
    obtain ⟨i, v, mv, e⟩ := w511153 w fun j => ⟨fun z => (m j).1 (by rw [← hw, z, zero_pow d.factorial_ne_zero]),
      (pow_le_one_iff_of_nonneg (norm_nonneg _) d.factorial_ne_zero).1 (by rw [← norm_pow, hw]; exact (m j).2)⟩
    exact ⟨i, v, mv, (congrArg φ (funext fun j => (congrArg (fun u : V a => u j ^ d.factorial) e).trans (hw j))).trans q⟩

theorem w002935 (o : w580223 ζ F) (b : w524132 T) (l : r ≤ T) : ∃ 𝒮 : Finset (MvPolynomial (Option (Fin r)) ℂ),
    (∀ Q, w417379 ζ T Q → rename (finSuccEquiv r) Q ∈ 𝒮) ∧ (∀ P ∈ 𝒮, ∀ p, (v892529 P p).natDegree ≠ 0 → pderiv none P ∈ 𝒮) ∧
      ∀ 𝒬 ⊆ 𝒮, w417379 ζ (F^[3] T) (∏ P ∈ 𝒬, P) := by
  have w747348 := o.w641148 b 1
  have u := o.le 1 T
  have r1 := v081207 o b l
  have hL : ∀ j ≤ T, w060607.w857491^[3] (F^[1] T) * T ^ j ≤ A 2 (F^[1] T) := fun j h => w693945.v665522 w747348 (w060607.w461592 w747348) (w693945.w857491 w747348 (j := 0) u (h.trans u))
  obtain ⟨S, cS, hS⟩ := w799618 (ζ := ζ) (κ := Option (Fin r)) (w693945.w641148 w747348 (j := 2)) le_rfl
    (by rw [Fintype.card_option, Fintype.card_fin]; exact w693945.ad w747348 (w693945.v381367 (o.w042251 0 T)) (w693945.v381367 r1))
  rw [w693945.w400815] at cS
  have mk : ∀ P, (∃ j ≤ T, w447730 ζ T (w060607.w857491^[3] (F^[1] T) * T ^ j) P ∧ ∀ p, (v892529 P p).natDegree + j ≤ T) → P ∈ S.filter fun P =>
      ∃ j ≤ T, w447730 ζ T (w060607.w857491^[3] (F^[1] T) * T ^ j) P ∧ ∀ p, (v892529 P p).natDegree + j ≤ T := fun P ⟨j, h, z⟩ =>
    Finset.mem_filter.2 ⟨(hS P).2 (z.1.v116123 (w693945.v381367 u) (hL j h)), j, h, z⟩
  refine ⟨_, fun Q h => mk _ ?_, fun P m p d => mk _ ?_, fun 𝒬 sub => ?_⟩
  · have z := (h.w747758 o (k := 0) u (by rw [Fintype.card_fin]; exact r1)).rename (finSuccEquiv r)
    exact ⟨0, T.zero_le, by rw [pow_zero, mul_one]; exact z, fun p => (w749150 _ p).trans z.v957260⟩
  · obtain ⟨j, -, z, q⟩ := (Finset.mem_filter.1 m).2
    have := q p
    refine ⟨j + 1, by omega, by rw [pow_succ, ← mul_assoc]; exact z.v282541 none, fun p' => ?_⟩
    have := q p'
    have := Polynomial.natDegree_derivative_le (v892529 P p')
    rw [← w528898]
    omega
  · have z := w447730.v227210 (ζ := ζ) (d := fun _ => T) (L := fun _ => A 2 (F^[1] T)) (p := fun P => P) 𝒬 fun P m =>
      (Finset.mem_filter.1 (sub m)).2.elim fun j h => h.2.1.mono le_rfl (hL j h.1)
    have n := (Finset.card_le_card (sub.trans (Finset.filter_subset _ _))).trans cS
    have e : F^[1] (F^[1] T) ≤ F^[3] T := (w875098 F 1 1 T).trans_le (o.mono T (by omega))
    rw [Finset.sum_const, Finset.prod_const, smul_eq_mul] at z
    exact z.v116123 ((w020604 o (w693945.v665522 w747348 n (w693945.v381367 u))).trans e) ((w020604 o (w693945.w857491 w747348 (w693945.up le_rfl) n)).trans e)

theorem v791119 (cmp : w720146) (ref : w689938) (ord : w453838) (w314679 : w240200) (w025910 : w057177) (fb : w811979) : w710748 := fun s ζ F R R₁ r o b l u w321856 => by
  obtain ⟨𝒮, h1, h2, h3⟩ := w002935 o b l
  have w462446 := o.w641148 b 3
  have w747348 : w524132 R₁ := le_trans (o.w641148 b 5) u
  have w249014 : (F^[3] R).factorial ≤ R₁ := ((w020604 o (w693945.w249014 w462446 (j := 0) le_rfl)).trans_eq (w875098 F 1 3 R)).trans ((o.mono R (by omega)).trans u)
  refine w321856.v011456 (R₁ := F^[83] R₁) Fin.tail (Set.mapsTo_univ _ _) (fun a φ c q => ?_) (o.mono R₁ (by omega))
    (((v728589 o (o.w641148 w747348 83) (o.le 83 R₁) le_rfl).trans_eq (w875098 F 1 83 R₁)).trans (o.mono R₁ (by omega)))
  refine (v537254 cmp ref ord w025910 fb o w747348 c w249014 h2 h3 fun Q z x m x' m' => w314679 _ ζ F _ o w462446 r (l.trans (o.le 3 R)) Q z _ _ fun P w880167 => ?_).mono
    le_rfl (fun p m => m.2) fun a' ψ _ g Q z => ?_
  · rw [w875098] at w880167
    exact (q P w880167).elim (fun h => iff_of_true (h x m) (h x' m')) fun h => iff_of_false (h x m) (h x' m')
  · have e : ∀ p : V (r + 1), (v892529 (rename (finSuccEquiv r) Q) (Fin.tail p)).eval (p 0) = eval p Q := fun p => by
      rw [w768148, eval_rename]
      congr 2
      funext i
      induction i using Fin.cases <;> simp [Fin.tail]
    simpa only [e] using g _ (h1 Q z)

theorem v382616 (st : w710748) : w550986 := fun s ζ F R r o b l => by
  induction r generalizing R with
  | zero =>
    refine (w310941.v122109 (φ := id) (Q := w388782 ζ R) ⟨⟨l, l, 0, l, id, ⟨analyticOnNhd_id, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩,
      fun _ _ => Function.injective_of_subsingleton _⟩ (fun Q _ => ?_) (le_trans (by norm_num) b)).mono le_rfl fun p _ => ⟨p, fun i => i.elim0, rfl⟩
    exact (em (eval 0 Q = 0)).imp (fun h x _ => Subsingleton.elim 0 x ▸ h) fun h x _ => Subsingleton.elim 0 x ▸ h
  | succ r ih =>
    have l' : r ≤ R := by omega
    have := st s ζ F R _ r o b l' (o.le _ _) (ih _ (o.w641148 b 5) (l'.trans (o.le 5 R)))
    rwa [w875098, w875098, show 110 + 115 * r + 5 = 115 * (r + 1) by omega] at this
end w399838.v999912.w536213

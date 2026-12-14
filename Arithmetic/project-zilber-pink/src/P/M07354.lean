import P.M22433
import P.M85176
import P.M48749

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w114293
open w581521 w399838.K Matrix MvPolynomial Filter Topology
open w810138 (w478944)
open w240050 (w773707 w151962 w053045 w113903)
open w240050.w400646 (w317114 w713768 w359074)
open w240050.K (w081364 w736954 w944984 w011259 w818455)
variable {D : w063846} {K : w151962 D} {c : w773707 D} {F : ℕ → ℕ} {k a r s w d M R B Z : ℕ} {u u' θ : w295602 D.n ℝ → Fin r → ℂ} {β β' : w427199 D.n ℚ}

theorem w022064 (p : 0 < a) (t : ℂ) : ∀ᶠ z in 𝓝 t, z ^ a = t ^ a → z = t := by
  have f : ({z | z ^ a = t ^ a} \ {t}).Finite :=
    (Polynomial.nthRoots a (t ^ a)).finite_toSet.subset fun z h => (Polynomial.mem_nthRoots p).2 h.1
  filter_upwards [f.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl] with z h e
  exact by_contra fun n => h ⟨e, n⟩
theorem w733006 (p : 0 < a) (x : Fin r → ℂ) : ‖x‖ ^ a ≤ ‖fun I : Fin a → Fin r => ∏ l, x (I l)‖ := by
  cases isEmpty_or_nonempty (Fin r)
  · rw [Subsingleton.elim x 0, norm_zero, zero_pow p.ne']; exact norm_nonneg _
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖x i‖
  refine (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) a).trans
    (le_of_eq_of_le ?_ (norm_le_pi_norm _ fun _ => i))
  simp
theorem w563144 (z : 2 ≤ Z) : w123946 Z Complex.I :=
  ⟨.X ^ 2 + .C 1, (Polynomial.monic_X_pow_add_C _ two_ne_zero).ne_zero, Polynomial.natDegree_X_pow_add_C.trans_le z, fun i => by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]; split_ifs <;> omega, by simp⟩
theorem w780564 (z : w524132 Z) (l : a ≤ Z) {x : Fin r → ℂ} (h : w119390 Z x) : w119390 (A 1 Z) fun I : Fin a → Fin r => ∏ l, x (I l) := by
  obtain ⟨n, t, t0, h⟩ := h
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  refine ⟨fun e => Finset.prod_ne_zero_iff.2 (fun _ _ => n) (congrFun e fun _ => i), t ^ a, pow_ne_zero _ t0, fun I => ?_⟩
  have := w060607.w924825 (s := Finset.univ) (f := fun l => t * x (I l)) (by simpa using l) fun l _ => h _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact w203318 this (w060607.w461592 z)
theorem w888275 {x : Fin r → ℂ} {σ : ℂ ≃+* ℂ} (f : w409063 Z σ) (h : w119390 Z x) : w478944 (σ ∘ x) x :=
  let ⟨t, t0, h⟩ := h.2
  ⟨σ t / t, div_ne_zero ((map_ne_zero σ).2 t0) t0, funext fun i => show x i = σ t / t * σ (x i) by
    rw [div_mul_eq_mul_div, ← map_mul, f _ (h i), mul_div_cancel_left₀ _ t0]⟩
theorem w582664 {σ : ℂ ≃+* ℂ} (z : w524132 Z) (l : r ≤ Z) (f : w409063 Z σ) (h : w671894 Z fun p => ∃ y ∈ D.X, w478944 (u y) p) : w780447 σ u := fun y m =>
  have e := fun τ f => (v783589.w620623 _ Z _ z ((Fintype.card_fin r).trans_le l) h).2.2 τ f _ ⟨y, m, 1, one_ne_zero, (one_smul _ _).symm⟩
  ⟨(e σ f).imp fun x ⟨a, t, t0, b⟩ => ⟨a, t⁻¹, inv_ne_zero t0, by rw [b, inv_smul_smul₀ t0]⟩,
    (e σ.symm fun v a => σ.symm_apply_eq.2 (f v a).symm).imp fun x ⟨a, t, t0, b⟩ => ⟨a, σ t, (map_ne_zero σ).2 t0,
      funext fun i => (σ.symm_apply_eq.1 (congrFun b i)).trans (map_mul σ _ _)⟩⟩
theorem den (h : w599178 Z β) (i j) : (β i j).den ∣ Z.factorial :=
  Nat.dvd_factorial (β i j).den_pos ((v783589.w085240 Z _ (w891315.w174985 (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1
theorem w294206 (w924829 : w581521.F.w311857) (w599009 : w581521.F.w997614) (w059456 : w581521.F.w406020) {y} (z : w524132 Z) (n : D.n ≤ Z) (h : D.v463352 D β) (q : w599178 Z β) (c : w145145 D Z y) :
    w145145 D (A 1 Z) (w343542 β *ᵥ y) := by
  obtain ⟨-, -, a, b, -⟩ := w599009 D D _ _ y h (L.w115923 (w924829 D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩).2.2.2.2.1)
  exact ⟨((w059456 D).2.1 _ (h.2.2.2 y c.1.1)).2 ((congrArg (D.w457948 · _) b).trans (a.trans (((w059456 D).2.1 y c.1.1).1 c.1))),
    w337339.v481252 z n (fun x => w891315.w174985 (Rat.castHom ℝ) (q x.1 x.2.1)) c.2⟩
theorem w063214 (m : 3 ∣ M) (b : w053045 M k θ) : w806956 D k θ := ⟨b.2.1, fun j f h =>
  let ⟨_, p, e⟩ := b.2.2.2.2 j f (w632733.K.w414554 h m)
  (w337339.hb p).imp fun _ h y hy => (congrArg _ (e y hy)).trans_le (h _)⟩
theorem w028717 (p : 0 < a) (h : w806956 D k u) : w806956 D (k * a * 1) (w644741 D a u) := ⟨mul_pos (mul_pos h.1 p) one_pos, fun j f m => by
  rw [mul_one, mul_assoc] at m
  obtain ⟨C, e⟩ := h.2 _ f m
  refine ⟨|C|, fun y hy => (e y hy).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (w733006 p _) j⟩
theorem w375525 (y) : w113903 D β k θ y = fun i => (D.w825404 ((w343542 β).map Complex.ofReal) y ^ k)⁻¹ * θ (w343542 β *ᵥ y) i :=
  funext fun _ => div_eq_inv_mul _ _
theorem w514042 (g : w265480 F) (t : w885589 F^[3]) (q : w161096 F D R) (b : R ≤ B) (l : v080436 M B) {η : w295602 D.n ℝ → Fin s → ℂ} (e : w = k * a)
    (z : w + s + 1 + r ^ a ≤ B) (bs : w053045 M w η) (v : Val F D B η) (w357546 : ∀ i, D.w387038 M k (u · i)) (w293545 : w806956 D k u) (v' : Val F^[2] D B u) :
    w309431 D (w123946 (F^[27] B)) 1 η (w644741 D a u) := by
  subst e
  have f : F ≤ F^[3] := w429721 g (j := 1) (by omega)
  refine (t D R (q.mono f le_rfl) B b M _ _ η 1 _ _ l (by simpa using z) (w992810 bs) (v.mono f le_rfl) (fun I => ?_)
    (w028717 (Nat.pos_of_mul_pos_left bs.2.1) w293545) fun B' b' y c => ?_).mono fun x h =>
      w203318 h (congrFun (Function.iterate_mul F 3 9) B).ge
  · have := w632733.K.w951748 Finset.univ (F := fun l y => u y (I l)) (a := fun _ => k) fun l _ => w357546 _
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm, ← mul_one (k * a)] at this
  have o : B ≤ F^[2] B' := le_trans b' (w429721 g (j := 0) (by omega) B')
  exact (w780564 (le_trans q.sd.1 (b.trans o)) (le_trans ((Nat.le_mul_of_pos_left a w293545.1).trans (by omega)) o) (v' B' b' y c)).mono
    ((w337339.v191352 g le_rfl).trans_eq (Function.iterate_succ_apply' F 2 B').symm)

section
variable (cn : w964983.w731612) (hc : Lie.w725101) (ce : Lie.w264051) (K) (h : D.v463352 D β) (h' : D.v463352 D β') (i : β * β' = 1) (a₁ : ∀ i j, (β i j).den ∣ d)
  (a₂ : ∀ i j, (β' i j).den ∣ d)
include cn hc ce K h h' i a₁ a₂
open w581521.L w581521.w234091.v747052 in
theorem w071601 {f} (m : D.w387038 M k f) : D.w387038 (M * (d * d)) k (w240050.v276258 D (w343542 β) k f) := by
  refine ⟨w240050.K.w719392 cn hc ce K.tow122178 (w011259 h) m.1, fun γ g y hy => ?_⟩
  obtain ⟨δ, g', e⟩ := w105176.w391106 h.2.2.1 ((Set.image_subset_iff.2 h.2.2.2).antisymm fun y m => ⟨_, h'.2.2.2 y m,
    show w343542 β *ᵥ w343542 β' *ᵥ y = y by rw [mulVec_mulVec, ← w932100, i, w261683, one_mulVec]⟩) i (mul_eq_one_comm.1 i) a₁ a₂ g
  have : w964983.v276258 D γ k (w240050.v276258 D (w343542 β) k f) y = w240050.v276258 D (w343542 β) k f y := by
    rw [w081364, w736954 cn _ (w818455 cn g) hy, ← e, ← w736954 cn _ (w011259 h) hy, ← w081364]
    exact congrArg (· / _) (w359074 cn m g' (h.2.2.2 y hy))
  exact ((div_eq_iff (pow_ne_zero k (w964983.P.w733844 cn (v783488.w851393.w206181 g) hy).1)).1 this).trans (mul_comm _ _)
open w581521.L w581521.w234091.v747052 in
theorem w278626 (lv : w581521.F.w249175) (dg : w577989) (p : 0 < d) (m : w806956 D k θ) : w806956 D k (w113903 D β k θ) := ⟨m.1, fun j f w357546 => by
  have i' := mul_eq_one_comm.1 i
  refine ((dg D k _ θ m).2 _ _ j _ (w926680.J.w441847 lv (by positivity)) (w926680.J.w182496 (w071601 K cn hc ce h' h i' a₂ a₁ w357546))).imp fun C e y hy => ?_
  have e₁ : f y = w240050.v276258 D (w343542 β) (k * j) (w240050.v276258 D (w343542 β') (k * j) f) y := by
    rw [w736954 cn _ (w011259 h) hy, ← w932100, i', w261683, w944984 cn hy]
  refine le_of_eq_of_le (congrArg _ (e₁.trans (div_eq_inv_mul _ _))) ?_
  rw [show w113903 D β k θ y = (D.w825404 ((w343542 β).map Complex.ofReal) y ^ k)⁻¹ • θ (w343542 β *ᵥ y) from w375525 y, norm_smul, mul_pow, norm_mul, pow_mul, ← inv_pow, norm_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (e _ (h.2.2.2 y hy)) (by positivity)⟩
end

variable (w648164 : w240050.w410158)
include w648164
theorem w567805 {t : ℂ} (h : K.w031389 c k u (t • u)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous 1) (f : P.map (c.σ : ℂ →+* ℂ) = P) :
    K.J c k (fun y => eval (u y) P) (t • fun y => eval (u y) P) := by
  have := (w648164 D K c).2.2.2.2.1 _ _ _ _ _ P h p
  rw [mul_one, f] at this
  exact w317114 w648164 this (fun _ _ => rfl) fun x _ => (w337339.hom p t (u x)).trans (by rw [pow_one]; rfl)
theorem v485831 (it : w240050.w291498) {τ : ℂ} (p : 0 < a) (t0 : τ ≠ 0) (h : K.w031389 c k u u') (n : u c.y' ≠ 0) (ho : ∀ i, D.w750543 (u · i))
    (v : K.w031389 c (k * a) (w644741 D a u) (τ • w644741 D a u)) : ∃ t : ℂ, t ≠ 0 ∧ K.w031389 c k u (t • u) := by
  obtain ⟨o, n⟩ := Function.ne_iff.1 n
  have m := c.ok.2.1
  have J := (w648164 D K c).2.2.2.1
  have e : ∀ I, ∀ᶠ x in 𝓝[D.X] c.y', w644741 D a u' x I = τ * w644741 D a u x I := fun I => by
    have := (w648164 D K c).2.2.2.2.1 _ k a u u' (∏ l, X (I l)) h (by
      simpa using IsHomogeneous.prod Finset.univ (fun l => X (I l)) (fun _ => 1) fun l _ => isHomogeneous_X ℂ _)
    simp only [map_prod, map_X, eval_X] at this
    exact ((J _ _ _ this).2.2.2.1 _).1 (v I)
  have w144888 := ((it D _).2.1 _ m ((it D _).1.1 (ho o) _ m)).1
  have nz := Tendsto.eventually_ne w144888 n
  have e0 : ∀ᶠ x in 𝓝[D.X] c.y', (u' x o / u x o) ^ a = τ := (e fun _ => o).mp (nz.mono fun x z w => by
    simp only [w644741, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at w
    rw [div_pow, w, mul_div_cancel_right₀ _ (pow_ne_zero _ z)])
  have e1 := e0.self_of_nhdsWithin m
  have q : ∀ᶠ x in 𝓝[D.X] c.y', (u' x o / u x o) ^ a = (u' c.y' o / u c.y' o) ^ a → u' x o / u x o = u' c.y' o / u c.y' o :=
    Tendsto.eventually (((it D _).2.1 _ m (J _ _ _ (h o)).2.1).1.div w144888 n) (w022064 p _)
  generalize u' c.y' o / u c.y' o = t at e1 q
  have t1 : t ≠ 0 := fun z => t0 (by rw [← e1, z, zero_pow p.ne'])
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one.2 p
  refine ⟨t, t1, fun i => ((J _ _ _ (h i)).2.2.2.1 _).2 ?_⟩
  filter_upwards [e (Fin.cons i fun _ => o), e0, nz, q] with x w w579066 z q
  simp only [w644741, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    (div_eq_iff z).1 (q (w579066.trans e1.symm))] at w
  exact mul_right_cancel₀ (pow_ne_zero b (mul_ne_zero t1 z)) (w.trans (by rw [← e1]; show _ = t * u x i * _; ring))

theorem w865205 (lv : w581521.F.w249175) (w924829 : w581521.F.w311857) (w599009 : w581521.F.w997614) (w059456 : w581521.F.w406020) (cn : w964983.w731612) (w537118 : w964983.w388141) (hc : Lie.w725101) (ce : Lie.w264051)
    (w899098 : v568754.w950072) (f670928 : w240050.w612598) (el : w240050.w159209) (it : w240050.w291498) (w309973 : w240050.w775187) (pf : w240050.w682469) (one : w052181) (dg : w577989) (w177191 : w412022 (A 20))
    (g : w265480 F) (w109547 : w885589 F^[3]) (ac : w550012 F) (co : w731612 F) : w351692 F := fun D R Q H K Y w942729 B hB N L σ f => by
  obtain ⟨s, e, w592866⟩ : ∃ s : Sc, (∀ j, s.v836415 j = F^[j] B) ∧ ∀ i j, F^[i] (s.v836415 j) = s.v836415 (i + j) :=
    ⟨w601798 g (le_trans Q.sd.1 hB), fun _ => rfl, fun i j => (Function.iterate_add_apply F i j B).symm⟩
  replace f : ∀ j ≤ 99 * 99, w409063 (s.v836415 j) σ := fun j l z h =>
    f z (w203318 h ((s.up l).trans_eq ((e _).trans (congrFun (Function.iterate_mul F 99 99) B))))
  have b : ∀ j, B ≤ s.v836415 j := fun j => (e 0).ge.trans s.up
  have b' : ∀ j, R ≤ s.v836415 j := fun j => le_trans hB (b j)
  have f2 : F ≤ F^[2] := w429721 g (j := 1) (by omega)
  obtain ⟨c, cm⟩ : ∃ c, w145145 D (s.v836415 1) c := by_contra fun n => one_ne_zero (Q.w345994 B hB (D.w499190 3) 0 (Nat.zero_le _) (fun _ => 1)
    ⟨le_rfl, by simp, (Subgroup.relIndex_self _).trans_le (L.1.trans_le L.2.2)⟩ (w926680.J.w484330.2 ⟨(w964983.P.w902096 D).one_mem, fun _ _ _ _ =>
      ((mul_one _).trans (pow_zero _)).symm⟩) (fun y h => (n ⟨y, h.mono (e 1).ge⟩).elim) _ w964983.P.w350410)
  obtain ⟨α, a1, a2, w962180⟩ := w177191 D _ c (w892406 Q.sd (b' 1)) cm
  replace a1 := w412931 a1 ((w349825 g (n := 3) (by omega) _).trans_eq (w592866 3 1))
  replace a2 := w412931 a2 ((w349825 g (n := 3) (by omega) _).trans_eq (w592866 3 1))
  have h := w962180.1.1
  have h' := ((el D).2.1 α w962180.1).1.1
  have i : α * α⁻¹ = 1 := mul_nonsing_inv α (Ne.isUnit fun z => (w011259 h).1.1.ne_zero
    (((Rat.castHom ℝ).map_det α).symm.trans ((congrArg _ z).trans (map_zero _))))
  have : w219439 s N 0 := ⟨L.2.2.trans (b 0)⟩
  have L' : v080436 (N * ((s.v836415 (3 + 1)).factorial * (s.v836415 (3 + 1)).factorial)) (s.v836415 7) :=
    ⟨mul_pos L.1 (by positivity), L.2.1.mul_right _, o097893 s _ _⟩
  obtain ⟨w, r, η, wd, sz, ⟨bs, -⟩, v⟩ := H _ (b' 7) _ _ L' (s.v836415 1).factorial_pos (o097893 s _ _)
  replace sz := sz.trans_eq (w592866 1 7)
  have w978985 : ∀ {k a t} {u : _ → Fin t → ℂ}, w = k * a → t ≤ F B → (∀ i, D.w387038 _ k (u · i)) → w806956 D k u → Val F^[2] D (s.v836415 11) u →
      w309431 D (fun z => σ z = z) 1 η (w644741 D a u) := fun {k a t u} w986238 l w357546 w293545 v' =>
    have : w219439 s (w + r) 8 := ⟨sz⟩
    have : w219439 s t 1 := ⟨l.trans (e 1).ge⟩
    have : w219439 s a 8 := ⟨((Nat.le_mul_of_pos_left a w293545.1).trans w986238.ge).trans (le_of_add_le_left sz)⟩
    (w514042 g w109547 Q (b' 11) (w962210 L' s.up) w986238 (o097893 s _ _) bs (v.mono le_rfl s.up) w357546 w293545 v').mono fun z h =>
      f _ (by omega) z (w203318 h (w592866 27 11).le)
  have lm : ∀ M, 3 ∣ M → M ∣ N → v080436 M B := fun M m n => ⟨Nat.pos_of_dvd_of_pos n L.1, m, (Nat.le_of_dvd L.1 n).trans L.2.2⟩
  have pm : ∀ M, 3 ∣ M → M ∣ N → ∃ a, w = Y.w M * a ∧ w309431 D (fun z => σ z = z) 1 η (w644741 D a (Y.η M)) := fun M m n =>
    have y := w942729 B hB M (lm M m n)
    have z := (Y.bs M (lm M m n).1 m).2
    ((Nat.dvd_factorial z.2.1 ((le_of_add_le_left y.1).trans (e 1).ge)).trans wd).imp fun a w986238 => ⟨w986238, w978985 w986238 (le_of_add_le_right y.1)
      (fun i => w632733.K.w414554 (z.2.2.1 i) (n.mul_right _)) (w063214 m z) (y.2.mono f2 (b 11))⟩
  have w462446 := (Y.bs 3 three_pos dvd_rfl).2
  have w501625 := w942729 B hB 3 (lm 3 dvd_rfl L.2.1)
  obtain ⟨ε, w140793, -⟩ := f670928 D
  obtain ⟨a, rfl, w042049⟩ := pm 3 dvd_rfl L.2.1
  have T := one D K _ _ _ w462446 σ ε α _ a r η c cm.1.1 w962180 w140793 L'.1 L'.2.1 bs (f 0 (by omega) _ (w563144 (le_trans (by decide) (s.w774495 0))))
    (fun i => f 1 (by omega) _ (w891315.w174985 Complex.ofRealHom (cm.2 (i, ()))))
    (w888275 (f _ (by omega)) ((v _ le_rfl c (cm.mono s.up)).mono (w592866 1 7).le))
    (w582664 (s.w774495 _) ((le_of_add_le_right sz).trans s.up) (f _ (by omega))
      (w933837 (co D R Q _ (b' _) _ _ _ η (w962210 L' s.up) sz bs (v.mono le_rfl s.up)) (w592866 9 _).le)) w042049
    (w978985 rfl (le_of_add_le_right w501625.1) (fun j => w071601 K cn hc ce h h' i (den a1) (den a2) (w632733.K.w414554 (w462446.2.2.1 j) L.2.1))
      (w278626 K cn hc ce h h' i (den a1) (den a2) lv dg (Nat.factorial_pos _) (w063214 dvd_rfl w462446)) fun B' o y c => by
        rw [w375525]
        exact w337339.w408068 (w501625.2 _ (((b 11).trans o).trans (w963061 g _)) _ ((w294206 w924829 w599009 w059456 (le_trans (s.w774495 11) o)
          (Q.sd.2.1.1.trans ((b' 11).trans o)) h (w412931 a1 (le_trans s.up o)) c).mono (w337339.v191352 g le_rfl)))
          (inv_ne_zero (pow_ne_zero _ (w240050.K.w692588 cn (w011259 h) c.1.1).1)))
  suffices w113447 : ∀ d : w773707 D, d.σ = σ → _ → w161820 K Y N d from fun y m => (T y m).imp (.imp fun d u => ⟨u.1, u.2.1, w113447 d u.1 u.2.2⟩)
    (.imp fun d u => ⟨u.1, u.2.1, w113447 d u.1 u.2.2⟩)
  rintro d rfl ⟨w030712, t, t0, j⟩
  refine ⟨w030712, fun M m n => ?_⟩
  obtain ⟨a', w986238, t₀, P, n0, hP⟩ := pm M m n
  obtain ⟨⟨j', w626790⟩, z⟩ := Y.bs M (lm M m n).1 m
  have y := w942729 B hB M (lm M m n)
  have rk : ∀ i, w240050.w879198 D (Y.w 3 * j') (Y.η M · i) := fun i => w626790 ▸ (w240050.w400646.v857391 cn w537118 w899098 (lm M m n).1 (z.2.2.1 i) (one_mem _)).2
  choose u' hu using fun i => (w309973 D K _ _ _ d.ok.1 ((pf D K _ _ _ w462446 _ d.ok.1 j').1 _ (rk i))).1 d rfl
  rw [← w626790] at hu
  rw [w986238] at j
  refine (v485831 w648164 it (a := a') (τ := d.σ t₀ * t / t₀) (u' := fun y i => u' i y) (Nat.pos_of_mul_pos_left (bs.2.1.trans_eq w986238))
    (div_ne_zero (mul_ne_zero ((map_ne_zero _).2 n0) t0) n0) hu ((dg D _ _ _ (w063214 m z)).1 _ d.ok.2.1) (fun i => (z.2.2.1 i).1.1)
    fun I => w317114 w648164 (w713768 w648164 (w567805 w648164 j (hP I).1 (MvPolynomial.ext _ _ fun μ => (coeff_map _ _ _).trans ((hP I).2.1 μ))) t₀)
      (fun x m => ((hP I).2.2 x m).symm) fun x m => ?_).imp fun t' w630743 => ⟨w630743.1, fun γ hγ i => ?_⟩
  · show d.σ t₀ * (t * eval (η x) (P I)) = d.σ t₀ * t / t₀ * w644741 D a' (Y.η M) x I
    rw [(hP I).2.2 x m]; field_simp
  obtain ⟨G, g1, g2⟩ := ac D R Q _ (b' 1) M _ _ _ (w962210 (lm M m n) (b 1)) (y.1.trans (e 1).ge) (w992810 z) (y.2.mono le_rfl (b 1)) γ hγ
  have ev : ∀ x ∈ D.X, eval (Y.η M x) (∑ l, C (G i l) * X l) = w964983.v276258 D γ (Y.w M) (Y.η M · i) x := fun x m => by
    rw [g2 x m]; simp [mulVec, dotProduct]
  refine w317114 w648164 (w567805 w648164 w630743.2 (IsHomogeneous.sum _ _ _ fun l _ => (isHomogeneous_X ℂ l).C_mul _) ?_) ev fun x m => congrArg (t' * ·) (ev x m)
  simp only [map_sum, map_mul, map_C, map_X]
  exact Finset.sum_congr rfl fun l _ => congrArg (C · * _) (f _ (by omega) _ (w203318 (g1 i l) (w592866 9 1).le))

end w399838.w561525.w114293

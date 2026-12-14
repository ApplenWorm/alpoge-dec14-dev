import P.M11868
set_option autoImplicit false

namespace w901613.C
open E291425 MvPolynomial
noncomputable section
variable {K : Type} [Field K]

def comp {N e e' : ℕ} (f : v838904 K N e) (g : v838904 K N e') : v838904 K N (e * e') :=
  ⟨fun i => aeval f.F (g.F i), fun i => (g.hom i).aeval _ f.hom, fun x h => f.w458269 x (congrFun
    (g.w458269 (fun i => aeval x (f.F i)) fun i => (comp_aeval_apply f.F (aeval x) _).symm.trans (h i)))⟩
theorem w275219 {N e e' : ℕ} {f : v838904 K N e} {g : v838904 K N e'} {X Y Z : Set (v954643 K N)} (h : f.v006515 X Y)
    (h' : g.v006515 Y Z) : (comp f g).v006515 X Z := fun x hx => by
  obtain ⟨a, a0, a1⟩ := h x hx
  obtain ⟨b, w277002, w747348⟩ := h' _ a1
  refine ⟨b * a ^ e', mul_ne_zero w277002 (pow_ne_zero _ a0), ?_⟩
  convert w747348 using 1
  exact _root_.funext fun i => (mul_assoc _ _ _).trans (congrArg (b * ·) ((congrArg (a ^ e' * ·)
    (comp_aeval_apply f.F (aeval x) (g.F i))).trans (w399216 (g.hom i) a (f.v089970 x)).symm))

theorem w722571 [NumberField K] {σ : Type} [Finite σ] (s₀ : σ) {q n : ℕ} (Y : σ → Set (v954643 K 1)) (d : σ → ℕ)
    (hY : ∀ s, (Y s).Finite ∧ 0 ∉ Y s ∧ v893965 n (Y s))
    (h : ∀ s, ∃ (s' : σ) (m : ℕ) (ψ : v838904 K 1 m), 0 < m ∧ m ≤ q ∧ (m = 1 → d s < d s') ∧ ψ.v006515 (Y s) (Y s')) :
    ∃ H₀ : ℝ, ∀ T, ∃ C : v887503 K q n T, ∀ ν ≤ T, w135607 H₀ (C.Y ν) := by
  obtain ⟨B, hB⟩ := (Set.finite_range d).bddAbove
  have w126701 : ∀ (r : ℕ) s, B < d s + r → ∃ (s' : σ) (m : ℕ) (ψ : v838904 K 1 m), (2 ≤ m ∧ m ≤ q) ∧ ψ.v006515 (Y s) (Y s') := by
    intro r
    induction r with
    | zero => exact fun s e => absurd (hB ⟨s, rfl⟩) e.not_ge
    | succ r ih =>
      intro s e
      obtain ⟨s', m, ψ, a, b, c, p⟩ := h s
      rcases eq_or_ne m 1 with rfl | m1
      · obtain ⟨s'', m', ψ', a', p'⟩ := ih s' (by have := c rfl; omega)
        exact ⟨s'', _, comp ψ ψ', by omega, w275219 p p'⟩
      · exact ⟨s', m, ψ, by omega, p⟩
  choose w733626 m ψ a p using fun s => w126701 (B + 1) s (by omega)
  obtain ⟨H, hH⟩ := ((Set.finite_iUnion fun s => (hY s).1).image ht).bddAbove
  let s : ℕ → σ := fun ν => ν.rec s₀ fun _ => w733626
  exact ⟨H, fun T => ⟨⟨fun ν => m (s ν), fun ν => ψ (s ν), fun ν => Y (s ν), fun ν _ => a _, fun ν _ => p _,
    fun ν _ => (hY _).2.2⟩, fun ν _ x hx => ⟨fun e => (hY _).2.1 (e ▸ hx), hH ⟨x, Set.mem_iUnion.2 ⟨_, hx⟩, rfl⟩⟩⟩⟩

theorem w839729 [Infinite K] {n : ℕ} {Y : Set (v954643 K 1)} (V : Finset K) (hn : n < V.card) (h : ∀ c ∈ V, ![c, 1] ∈ Y) :
    v893965 n Y := by
  rintro ⟨G, m, w586492, g1, g2, w731638⟩
  have ev : ∀ c : K, (aeval ![Polynomial.X, 1] G : Polynomial K).eval c = aeval ![c, 1] G := fun c => by
    rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply]
    exact congrArg (aeval · G) (_root_.funext (Fin.forall_fin_two.2 (by simp)))
  have h1 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ V
    (fun c hc => (ev c).trans (by_contra (w731638 _ (h c hc))))
    ((aeval_natDegree_le (n := 1) G (g1.totalDegree_le.trans g2) _ (Fin.forall_fin_two.2 (by simp))).trans_lt (by omega))
  refine mul_ne_zero w586492 (X_ne_zero 1) (MvPolynomial.funext fun y => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro n
  have h2 := ev ((y 1)⁻¹ * y 0)
  rw [h1, Polynomial.eval_zero, ← show (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] from
    _root_.funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩), w399216 g1] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (inv_ne_zero n))

theorem w037300 {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (G : w704041 k 2) : w042895 G →
    ∃ (r : ℕ) (C : Fin r → w300491 k 2), ∑ i, (C i).e ≤ G.totalDegree ∧ G ∣ ∏ i, (C i).H := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h.1
  | h₂ x hx => exact fun _ => ⟨0, Fin.elim0, Nat.zero_le _, hx.dvd⟩
  | h₃ a p ha hp ih =>
    intro h
    obtain ⟨r, C, h1, h2⟩ := ih (h.v873494 (dvd_mul_left _ _))
    obtain ⟨P, h3⟩ := w809121 (h.v873494 (dvd_mul_right _ _)) hp
    refine ⟨r + 1, Fin.cons P C, ?_, ?_⟩
    · rw [Fin.sum_univ_succ, totalDegree_mul_of_isDomain hp.ne_zero ha]
      exact add_le_add (totalDegree_le_of_dvd_of_isDomain h3.dvd hp.ne_zero) h1
    · rw [Fin.prod_univ_succ]
      exact mul_dvd_mul h3.symm.dvd h2

abbrev v921748 (K : Type) [Field K] : Type := Projectivization K (Fin 3 → K)
theorem w143355 (p q : v921748 K) (c : w702044 K) (h : up p.rep = c • up q.rep) : p = q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 q.rep_nonzero
  rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨p.rep i / q.rep i, _root_.funext fun j => (algebraMap K (w702044 K)).injective ?_⟩
  have a : algebraMap K (w702044 K) (p.rep i) = c * algebraMap K _ (q.rep i) := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, a, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hi)]
  exact (congrFun h j).symm
theorem w318475 (x : Fin 3 → K) (A : MvPolynomial (Fin 3) K) :
    eval (up x) (map (algebraMap K (w702044 K)) A) = algebraMap K _ (eval x A) := (MvPolynomial.map_eval _ x A).symm

section
variable {δ : ℕ} (f : w201436 K δ)
theorem w928304 {x : Fin 3 → K} (h : x ≠ 0) : f.v089970 x ≠ 0 := fun e => h (_root_.funext fun i => (map_eq_zero _).1 (congrFun
  (f.w458269 (up x) fun j => by rw [aeval_def, ← eval_map, w318475, show eval x (f.F j) = 0 from congrFun e j, map_zero]) i))
def v662648 (p : v921748 K) : v921748 K := .mk K _ (w928304 f p.rep_nonzero)
theorem v480059 (p : v921748 K) (n : ℕ) : ∃ c : K, c ≠ 0 ∧ ((v662648 f)^[n] p).rep = c • f.v089970^[n] p.rep := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  | succ n ih =>
    obtain ⟨c, c0, e⟩ := ih
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K _ (w928304 f ((v662648 f)^[n] p).rep_nonzero)
    refine ⟨a * c ^ δ, mul_ne_zero a.ne_zero (pow_ne_zero _ c0), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mul_smul]
    refine ha.symm.trans (congrArg (fun u : Fin 3 → K => (a : K) • u) ?_)
    rw [e]
    exact _root_.funext fun i => w399216 (f.hom i) c _
theorem w457248 (S : Finset (v921748 K)) (h : ∀ p ∈ S, f.w949109 p.rep) : ∃ Z : Set (v921748 K), Z.Finite ∧ (∀ p ∈ S, p ∈ Z) ∧
    Set.MapsTo (v662648 f) Z Z ∧ Set.InjOn (v662648 f) Z ∧ ∀ p ∈ Z, f.v930451 p.rep := by
  have h1 : ∀ p ∈ S, ∃ n > 0, Function.IsPeriodicPt (v662648 f) n p := fun p hp => by
    obtain ⟨n, c, n0, e⟩ := h p hp
    obtain ⟨a, -, e'⟩ := v480059 f p n
    refine ⟨n, n0, ?_⟩
    change (v662648 f)^[n] p = p
    rw [← ((v662648 f)^[n] p).mk_rep]
    exact ((Projectivization.mk_eq_mk_iff' K _ _ _ p.rep_nonzero).2 ⟨a * c, by rw [e', e, mul_smul]⟩).trans p.mk_rep
  have h2 : (⋃ p ∈ S, Set.range fun n => (v662648 f)^[n] p) ⊆ Function.periodicPts (v662648 f) := by
    simp only [Set.iUnion_subset_iff, Set.range_subset_iff]
    exact fun p hp m => (h1 p hp).imp fun n e => ⟨e.1, e.2.apply_iterate m⟩
  refine ⟨⋃ p ∈ S, Set.range fun n => (v662648 f)^[n] p, S.finite_toSet.biUnion fun p hp => ?_,
    fun p hp => Set.mem_biUnion hp ⟨0, rfl⟩, fun q hq => ?_,
    (Function.bijOn_periodicPts (v662648 f)).injOn.mono h2, fun p hp => ?_⟩
  · obtain ⟨n, n0, e⟩ := h1 p hp
    exact ((Set.finite_lt_nat n).image fun m => (v662648 f)^[m] p).subset
      (Set.range_subset_iff.2 fun m => ⟨_, Nat.mod_lt m n0, e.iterate_mod_apply m⟩)
  · obtain ⟨p, hp, m, rfl⟩ := Set.mem_iUnion₂.1 hq
    exact Set.mem_biUnion hp ⟨m + 1, Function.iterate_succ_apply' _ _ _⟩
  · obtain ⟨n, n0, e⟩ := h2 hp
    obtain ⟨a, a0, e'⟩ := v480059 f p n
    rw [e.eq] at e'
    exact ⟨0, n, a⁻¹, n0, (eq_inv_smul_iff₀ a0).2 e'.symm⟩
def w199037 (h : 0 < δ) : E291425.v838904 (w702044 K) 2 :=
  ⟨fun i => map (algebraMap K _) (f.F i), δ, h, fun i => (f.hom i).map _, fun y e => f.w458269 y fun i => by
    rw [aeval_def, ← eval_map]; exact e i⟩
theorem w804247 (h : 0 < δ) (p : v921748 K) : ∃ a : w702044 K, a ≠ 0 ∧ up (v662648 f p).rep = a • (w199037 f h).v987712 (up p.rep) := by
  obtain ⟨a, a0, e⟩ := v480059 f p 1
  refine ⟨algebraMap K _ a, (map_ne_zero _).2 a0, _root_.funext fun i => ?_⟩
  exact (congrArg (algebraMap K (w702044 K)) (congrFun e i)).trans ((map_mul _ _ _).trans
    (congrArg (_ * ·) (w318475 p.rep (f.F i)).symm))
end

def w588642 (P : w300491 (w702044 K) 2) (v : w877358 (w702044 K) P.Φ) (p : v921748 K) : Prop := v050344 P v ∧ v.w615998 P.y (up p.rep)
theorem w588642.eq {P : w300491 (w702044 K) 2} {v : w877358 (w702044 K) P.Φ} {p q : v921748 K} (h : w588642 P v p) (h' : w588642 P v q) : p = q :=
  (h'.2.v633342 h.2).elim (w143355 p q)

theorem w345972 : w950789 := by
  intro δ hδ
  refine ⟨δ ^ 2, δ + 7, fun K _ _ f D n S hG hS hc => ?_⟩
  classical
  have δ0 : 0 < δ := by omega
  obtain ⟨Z, w617143, w020316, w209388, w574720, w251368⟩ := w457248 f S hS
  obtain ⟨G, m, w586492, g1, g2, w731638⟩ := not_not.1 hG
  obtain ⟨w969539, w120277⟩ := w042895.w647353 (g1.map (algebraMap K (w702044 K)))
    ((map_ne_zero_iff _ (map_injective _ (algebraMap K (w702044 K)).injective)).2 w586492)
  have w393090 : ∀ p ∈ Z, eval (up p.rep) (map (algebraMap K (w702044 K)) G) = 0 := fun p hp => by
    rw [w318475, show eval p.rep G = 0 from by_contra (w731638 _ ⟨p.rep_nonzero, w251368 p hp⟩), map_zero]
  obtain ⟨r, C, c1, c2⟩ := w037300 _ w969539
  generalize map (algebraMap K (w702044 K)) G = G at w969539 w120277 w393090 c1 c2
  have w121947 : ∀ i, (C i).e ≤ D := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
  have w362988 : r ≤ D := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (C i).e) 1 fun i _ => (C i).w126749
    rw [Finset.card_fin, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨N, n1, w570428, w074350⟩ : ∃ N, δ * D * D ≤ N ∧ (2 * D + 3) * D * (n + 1) < N ∧ D * (N + (D ^ 2 + 1)) < S.card := by
    obtain ⟨w, hw⟩ : ∃ w, w = D + n + 1 := ⟨_, rfl⟩
    rw [← hw] at hc
    have a1 : D ≤ w := by omega
    have a2 : 0 < w ^ 3 := pow_pos (by omega) 3
    have a3 : D * D ≤ w ^ 3 := (Nat.mul_le_mul a1 a1).trans (sq w ▸ Nat.pow_le_pow_right (by omega) (by omega))
    have w560602 : (2 * D + 3) * D * (n + 1) ≤ 3 * w * w * w :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) a1) (by omega)
    refine ⟨(δ + 4) * w ^ 3, by nlinarith, by nlinarith, lt_of_le_of_lt ?_ hc⟩
    calc _ ≤ w * ((δ + 7) * w ^ 3) := Nat.mul_le_mul a1 (by nlinarith)
      _ = (δ + 7) * w ^ 4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨w161820, w779249⟩ : ∃ w161820 : (Σ i, w877358 (w702044 K) (C i).Φ × v921748 K) → Prop, ∀ s, w161820 s ↔ s.2.2 ∈ Z ∧ w588642 (C s.1) s.2.1 s.2.2 ∧
    ∃ t : Finset (v921748 K), N < t.card ∧ ∀ p ∈ t, p ∈ Z ∧ ∃ v, w588642 (C s.1) v p := ⟨_, fun _ => Iff.rfl⟩
  have w309973 : ∀ s, w161820 s → w673381 (C s.1) := fun s h => by
    obtain ⟨-, -, t, a, b⟩ := (w779249 s).1 h
    exact w593485 t (fun p => p.rep) (lt_of_le_of_lt ((Nat.mul_le_mul ((w121947 _).trans (Nat.le_mul_of_pos_left D δ0))
      (w121947 _)).trans n1) a) w143355 fun p hp => (b p hp).2.imp fun _ e => e.2
  have co : ∀ s, ∃ x, w161820 s → v405338 (C s.1) s.2.1 x ∧
      v893965 n {y | ∃ c, y = ![c, 1] ∧ ∃ p ∈ Z, p ≠ s.2.2 ∧ ∃ v, w588642 (C s.1) v p ∧ Val (C s.1) x v c} := fun s => by
    by_cases h : w161820 s
    swap
    · exact ⟨0, fun a => absurd a h⟩
    refine Exists.imp (fun _ a _ => a) ?_
    obtain ⟨-, h1, t, a, b⟩ := (w779249 s).1 h
    choose v w573381 using fun p : t.erase s.2.2 => (b p (Finset.mem_of_mem_erase p.2)).2
    have w456038 : ∀ w ∈ Finset.univ.image v, ∃ p ∈ Z, p ≠ s.2.2 ∧ w588642 (C s.1) w p := fun w hw => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hw
      exact ⟨p, (b p (Finset.mem_of_mem_erase p.2)).1, Finset.ne_of_mem_erase p.2, w573381 p⟩
    have w475049 : (2 * (C s.1).e + 3) * (C s.1).e * (n + 1) < (Finset.univ.image v).card := by
      rw [Finset.card_image_of_injective (f := v) _ fun p q e => Subtype.ext ((w573381 p).eq (e ▸ w573381 q)), Finset.card_univ,
        Fintype.card_coe]
      have := Finset.pred_card_le_card_erase (s := t) (a := s.2.2)
      have := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (w121947 s.1)) 3) (w121947 s.1))
      omega
    generalize Finset.univ.image v = T at w456038 w475049
    have w303567 : s.2.1 ∉ T := fun e => let ⟨_, _, a, b⟩ := w456038 _ e; a (b.eq h1)
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt w475049)
    obtain ⟨x₀, l1, w079641⟩ := v798554 (C s.1) (ne_of_mem_of_not_mem hw w303567)
    obtain ⟨x, w166225, w285968⟩ := w059339 h1.1 l1 w079641 T w303567 (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) w475049)
      fun w hw => let ⟨_, _, _, b⟩ := w456038 w hw; b.1
    obtain ⟨V, w924829, w568345⟩ := w166225.1.v896483 w285968 T w303567 w475049
    have w180261 : ∀ c ∈ V, ∃ a, algebraMap K _ a = c ∧ ∃ p ∈ Z, p ≠ s.2.2 ∧ ∃ v, w588642 (C s.1) v p ∧ Val (C s.1) x v a :=
      fun c hc => by
        obtain ⟨w, hw, e⟩ := w568345 c hc
        obtain ⟨p, p1, p2, w042049⟩ := w456038 w hw
        obtain ⟨a, rfl⟩ := w166225.val (w309973 s h) w042049.1 e
        exact ⟨a, rfl, p, p1, p2, w, w042049, e⟩
    choose! a a1 a2 using w180261
    refine ⟨x, w166225, w839729 (V.image a) ?_ fun c hc => ?_⟩
    · rw [Finset.card_image_of_injOn (f := a) (s := V) fun c hc c' hc' e => by rw [← a1 c hc, e, a1 c' hc']]
      omega
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
      exact ⟨_, rfl, a2 c' hc'⟩
  choose x hx using co
  have w733626 : ∀ s, w161820 s → ∃ (i : Fin r) (o : Over (w199037 f δ0) (C s.1) (C i)),
      (∀ v p, w588642 (C s.1) v p → w588642 (C i) (v163401 o.φ v) (v662648 f p)) ∧ w161820 ⟨i, v163401 o.φ s.2.1, v662648 f s.2.2⟩ := fun s h => by
    obtain ⟨h0, h1, t, a, b⟩ := (w779249 s).1 h
    have w450000 := (w199037 f δ0).w295335 w969539.2
    have w456038 := (((C s.1).w316870 w450000).1 (w949577 (C s.1) w450000 t (fun p => up p.rep) (lt_of_le_of_lt
      ((Nat.mul_le_mul (Nat.mul_le_mul_left δ (w120277.le.trans g2)) (w121947 _)).trans n1) a) w143355 fun p hp => ⟨by
        obtain ⟨c, c0, e⟩ := w804247 f δ0 p
        have w475049 : aeval (up (v662648 f p).rep) G = 0 := w393090 _ (w209388 (b p hp).1)
        rw [e, w399216 w969539.2, mul_eq_zero_iff_left (pow_ne_zero _ c0)] at w475049
        exact ((w199037 f δ0).w506261 _ G).trans w475049,
      (b p hp).2.imp fun _ e => e.2⟩)).trans (map_dvd (w199037 f δ0).pull c2)
    rw [map_prod] at w456038
    obtain ⟨i, -, w475049⟩ := (C s.1).w891689.exists_mem_finset_dvd w456038
    obtain ⟨o⟩ := w167382 _ w475049
    have w303567 : ∀ v p, w588642 (C s.1) v p → w588642 (C i) (v163401 o.φ v) (v662648 f p) := fun v p e => by
      obtain ⟨c, c0, e'⟩ := w804247 f δ0 p
      obtain ⟨w824431, u, w353047⟩ := o.v903378 e.2
      refine ⟨e.1.v163401 (fun _ => ⟨_, rfl⟩) o (w309973 s h), ?_⟩
      rw [e']
      refine ⟨smul_ne_zero c0 w824431, c • u, fun j => ?_⟩
      convert (w353047 j).smul c using 1
      rw [smul_sub, smul_mul_assoc, Pi.smul_apply, smul_eq_mul, map_mul, ← Algebra.smul_def]
    refine ⟨i, o, w303567, (w779249 _).2 ⟨w209388 h0, w303567 _ _ h1, t.image (v662648 f), ?_, fun q hq => ?_⟩⟩
    · rwa [Finset.card_image_of_injOn (w574720.mono fun p hp => (b p hp).1)]
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨w209388 (b p hp).1, (b p hp).2.elim fun v e => ⟨_, w303567 v p e⟩⟩
  have ne : ∃ s, w161820 s := by
    have w456038 : ∀ p : S, ∃ i, ∃ v : w877358 (w702044 K) (C i).Φ, v.w615998 (C i).y (up p.1.rep) := fun p => by
      have w475049 := map_dvd (eval (up p.1.rep)) c2
      rw [w393090 _ (w020316 _ p.2), zero_dvd_iff, map_prod, Finset.prod_eq_zero_iff] at w475049
      exact w475049.imp fun i e => (C i).w718779
        (fun e => p.1.rep_nonzero (_root_.funext fun j => (map_eq_zero _).1 (congrFun e j))) e.2
    choose c v w573381 using w456038
    obtain ⟨i, w475049⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := N + (D ^ 2 + 1)) (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ w362988) w074350)
    have w303567 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (c · = i)) fun p => ∃ w, w588642 (C i) w p.1
    have w824431 := w480884 (C i) ((Finset.univ.filter (c · = i)).filter fun p => ¬ ∃ w, w588642 (C i) w p.1)
      (fun p => up p.1.rep) (fun p q a e => Subtype.ext (w143355 _ _ a e)) fun p hp => by
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hp
        obtain rfl := (Finset.mem_filter.1 a).2
        by_contra e
        exact b ⟨v p, w338237 (w573381 p) fun w hw => by_contra fun n => e ⟨w, v p, n, hw, w573381 p⟩, w573381 p⟩
    have w353047 := Nat.pow_le_pow_left (w121947 i) 2
    obtain ⟨p, hp⟩ := Finset.card_pos.1
      (show 0 < ((Finset.univ.filter (c · = i)).filter fun p => ∃ w, w588642 (C i) w p.1).card by omega)
    obtain ⟨w, hw⟩ := (Finset.mem_filter.1 hp).2
    refine ⟨⟨i, w, p⟩, (w779249 _).2 ⟨w020316 _ p.2, hw, ((Finset.univ.filter (c · = i)).filter
      fun p => ∃ w, w588642 (C i) w p.1).image Subtype.val, ?_, fun q hq => ?_⟩⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]
      omega
    · obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
      exact ⟨w020316 _ q'.2, (Finset.mem_filter.1 hq').2⟩
  obtain ⟨μ, ⟨s₀, hs₀⟩, hμ⟩ := Int.exists_greatest_of_bdd (P := fun μ => ∃ s, w161820 s ∧ s.2.1.v121985 (x s) = μ)
    ⟨0, fun _ ⟨s, a, b⟩ => b ▸ (hx s a).1.1.neg.le⟩ (ne.elim fun s a => ⟨_, s, a, rfl⟩)
  have fin : ∀ i, (⋃ p ∈ Z, {v : w877358 (w702044 K) (C i).Φ | v.w615998 (C i).y (up p.rep)}).Finite :=
    fun i => w617143.biUnion fun p _ => w081876 _ _
  have : Finite {s // w161820 s ∧ s.2.1.v121985 (x s) = μ} := (Set.finite_iUnion fun i => ((fin i).prod w617143).image
    (Sigma.mk (β := fun i => w877358 (w702044 K) (C i).Φ × v921748 K) i)).subset fun s h =>
      let ⟨a, b, _⟩ := (w779249 s).1 h.1
      Set.mem_iUnion.2 ⟨s.1, s.2, ⟨Set.mem_biUnion a b.2, a⟩, rfl⟩
  refine w722571 (σ := {s // w161820 s ∧ s.2.1.v121985 (x s) = μ}) ⟨s₀, hs₀⟩ _ (fun s => (C s.1.1).e)
    (fun s => ⟨?_, ?_, (hx s.1 s.2.1).2⟩) fun s => ?_
  · refine (((fin s.1.1).biUnion fun v _ => Set.Subsingleton.finite (s := {c | Val (C s.1.1) (x s.1) v c})
      fun c a c' b => (algebraMap K (w702044 K)).injective (w007417 a b)).image fun c => ![c, 1]).subset ?_
    rintro _ ⟨c, rfl, p, a, -, v, b, e⟩
    exact ⟨c, Set.mem_biUnion (Set.mem_biUnion a b.2) e, rfl⟩
  · rintro ⟨c, e, -⟩
    exact zero_ne_one (congrFun e 1)
  obtain ⟨s, h, e⟩ := s
  obtain ⟨i, o, w456038, w475049⟩ := w733626 s h
  have w303567 := (hμ _ ⟨_, w475049, rfl⟩).trans e.ge
  obtain ⟨l, ψ, w702372, l1, w079641, -, w166225⟩ := v034202 (fun _ => ⟨_, rfl⟩) o (w309973 s h) (w309973 _ w475049) (hx s h).1 (hx _ w475049).1 w303567
  refine ⟨⟨_, w475049, (w303567.antisymm (v791119 o.φ (hx s h).1.1 (hx _ w475049).1.1).1).trans e⟩, l, ψ, w702372, l1.trans o.w768924,
    fun a => ?_, ?_⟩
  · have w824431 : v857391 o.φ * (C i).e = δ * (C s.1).e := o.w965123
    have w353047 := (C s.1).w126749
    rw [w079641 a, one_mul] at w824431
    change (C s.1).e < (C i).e
    nlinarith
  · rintro _ ⟨c, rfl, p, a, b, v, u, w⟩
    have w824431 : v662648 f p ≠ v662648 f s.2.2 := fun e => b (w574720 a ((w779249 s).1 h).1 e)
    obtain ⟨c', w353047⟩ := (v163401 o.φ v).w280025 ((hx _ w475049).1.1.reg _ fun e =>
      w824431 ((w456038 v p u).eq (e ▸ ((w779249 _).1 w475049).2.1)))
    obtain ⟨c', rfl⟩ := (hx _ w475049).1.val (w309973 _ w475049) (w456038 v p u).1 w353047
    obtain ⟨t, t0, t1⟩ := w166225 v c c' w w353047
    exact ⟨t, t0, c', t1, _, w209388 a, w824431, _, w456038 v p u, w353047⟩

end
end w901613.C

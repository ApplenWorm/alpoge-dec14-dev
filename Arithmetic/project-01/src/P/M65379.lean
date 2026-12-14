import P.M97280
import P.M91080
set_option autoImplicit false

namespace w901613.C
open E291425 MvPolynomial w018216
noncomputable section

theorem w815018 {R V : Type} [Field R] [MulAction R V] {F : V → V} {d : ℕ} (h : ∀ (c : R) x, F (c • x) = c ^ d • F x)
    (n : ℕ) (c : R) (x : V) : F^[n] (c • x) = c ^ d ^ n • F^[n] x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h, pow_succ, pow_mul]

section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {P P' : w300491 k 2}
theorem w541761 (G : w704041 k 2) : w042895 G → ∃ (r : ℕ) (C : Fin r → w300491 k 2), ∑ i, (C i).e ≤ G.totalDegree ∧
    (∀ i, (C i).H ∣ G) ∧ (∀ Q, Prime Q → Q ∣ G → ∃ i, Q ∣ (C i).H) ∧ ∀ i j, (C i).H ∣ (C j).H → i = j := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h.1
  | h₂ x hx => exact fun _ => ⟨0, Fin.elim0, Nat.zero_le _, (·.elim0),
      fun Q a b => absurd (isUnit_of_dvd_unit b hx) a.not_isUnit, (·.elim0)⟩
  | h₃ a p ha hp ih =>
    intro h
    obtain ⟨r, C, h1, h2, h3, h4⟩ := ih (h.v873494 (dvd_mul_left _ _))
    rw [totalDegree_mul_of_isDomain hp.ne_zero ha]
    by_cases e : p ∣ a
    · exact ⟨r, C, by omega, fun i => (h2 i).mul_left p,
        fun Q s t => h3 Q s ((s.dvd_or_dvd t).elim (·.trans e) id), h4⟩
    obtain ⟨P, h5⟩ := w809121 (h.v873494 (dvd_mul_right _ _)) hp
    have n : ∀ i, ¬ P.H ∣ (C i).H := fun i s => e ((h5.symm.dvd.trans s).trans (h2 i))
    refine ⟨r + 1, Fin.cons P C, ?_, Fin.cases (h5.dvd.mul_right a) fun i => (h2 i).mul_left p, fun Q s t =>
      (s.dvd_or_dvd t).elim (fun u => ⟨0, u.trans h5.symm.dvd⟩) fun u => (h3 Q s u).elim fun i v => ⟨i.succ, v⟩,
      Fin.cases (Fin.cases (fun _ => rfl) fun j s => absurd s (n j)) fun i => Fin.cases
        (fun s => absurd (((C i).w891689.associated_of_dvd P.w891689 s).symm.dvd) (n i))
        fun j s => congrArg _ (h4 i j s)⟩
    rw [Fin.sum_univ_succ]
    exact add_le_add (totalDegree_le_of_dvd_of_isDomain h5.dvd hp.ne_zero) h1
theorem w303145 {A : w704041 k 2} {r : ℕ} (hA : A.IsHomogeneous r) (S : Finset (w877358 k P.Φ)) (h : r * P.e < S.card)
    (hS : ∀ v ∈ S, ∃ x, v.w615998 P.y x ∧ eval x A = 0) : aeval P.y A = 0 := by_contra fun n => h.not_ge (by
  have := w644037 hA n S fun v w573381 => (hS v w573381).elim fun x s => (s.1.w454966 hA).2 s.2
  rw [← P.w314360] at this
  exact_mod_cast this)
theorem w660075 {ι : Type} (t : Finset ι) (C : ι → w300491 k 2) (h : ∀ i ∈ t, ∀ j ∈ t, (C i).H ∣ (C j).H → i = j)
    {G : w704041 k 2} (hG : w042895 G) (lt : G.totalDegree < t.card) : ∃ i ∈ t, aeval (C i).y G ≠ 0 := by
  by_contra n
  have h1 := totalDegree_le_of_dvd_of_isDomain (Finset.prod_dvd_of_isRelPrime (t := t) (s := fun i => (C i).H)
    (fun i a j b e => (C i).w891689.irreducible.isRelPrime_iff_not_dvd.2 fun s => e (h i a j b s))
    fun i a => ((C i).w316870 hG.2).1 (by_contra fun s => n ⟨i, a, s⟩)) hG.1
  rw [(IsHomogeneous.prod t _ (fun i => (C i).e) fun i _ => (C i).w425752.2).totalDegree
    (Finset.prod_ne_zero_iff.2 fun i _ => (C i).w425752.1)] at h1
  have h2 := Finset.card_nsmul_le_sum t (fun i => (C i).e) 1 fun i _ => (C i).w126749
  rw [smul_eq_mul] at h2
  omega
theorem v395425 {g : E291425.v838904 k 2} (o : Over g P' P) (n' : ¬ w105562 P') (n : ¬ w105562 P) {U : Finset (w877358 k P.Φ)} (hU : U.card = 3)
    {G : w704041 k 2} {r : ℕ} (hG : G.IsHomogeneous r) (h0 : aeval P'.y G ≠ 0)
    (h : ∀ v, v163401 o.φ v ∈ U → v.w929671 P'.y G 1) : v857391 o.φ ≤ r * P'.e := by
  classical
  have h1 := w145569 o.φ (U.biUnion (v288850 o.φ))
  have h2 := w644037 hG h0 (U.biUnion (v288850 o.φ)) fun v w573381 => h v (by simpa using w573381)
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, Finset.sum_biUnion fun a _ b _ e => Finset.disjoint_left.2 fun v s t =>
    e ((w324934.1 s).symm.trans (w324934.1 t)), w871555 n, w871555 n'] at h1
  simp only [w104825, Finset.sum_const, hU, smul_eq_mul, nsmul_one] at h1
  rw [← P'.w314360, ← Nat.cast_mul] at h2
  omega
theorem w244598 {g : E291425.v838904 k 2} (o : Over g P' P) (n : w105562 P) : w105562 P' := fun O a r e => by
  obtain ⟨z, hz⟩ := w913346 P (v163401 o.φ O)
  have := (v791119 o.φ ⟨r, by omega, fun _ _ _ => by omega⟩ hz).1
  have := hz.neg
  exact n _ z hz.reg (by omega)
variable (g : E291425.v838904 k 2) (b : ℕ)
def w213904 (x : Fin 3 → k) : Prop := ∃ G : w704041 k 2, w042895 G ∧ G.totalDegree ≤ b ∧
  ∀ y, y ≠ 0 → (∃ (m n : ℕ) (c : k), g.v987712^[m] y = c • g.v987712^[n] x) → eval y G = 0
def w912665 (P : w300491 k 2) : Set (w877358 k P.Φ) := {v | ∃ x, v.w615998 P.y x ∧ w213904 g b x}
variable {g b}
omit [IsAlgClosed k] [CharZero k] in
theorem w021757 {a : k} (a0 : a ≠ 0) (r : ℕ) (x : Fin 3 → k) : w213904 g b (a • g.v987712^[r] x) ↔ w213904 g b x := by
  refine exists_congr fun G => and_congr_right' (and_congr_right' (forall₂_congr fun y _ => imp_congr_left
    ⟨fun ⟨m, n, c, e⟩ => ⟨m, n + r, _, by rw [e, w815018 g.v501751, smul_smul, Function.iterate_add_apply]⟩,
      fun ⟨m, n, c, e⟩ => ⟨r + m, n, c ^ g.d ^ r * (a ^ g.d ^ n)⁻¹, ?_⟩⟩))
  rw [Function.iterate_add_apply, e, w815018 g.v501751, w815018 g.v501751, mul_smul,
    inv_smul_smul₀ (pow_ne_zero _ a0), ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm r]
theorem w486270 {g' : E291425.v838904 k 2} {r : ℕ} (h : ∀ x : Fin 3 → k, g'.v987712 x = g.v987712^[r] x) (o : Over g' P' P)
    (v : w877358 k P'.Φ) : v ∈ w912665 g b P' ↔ v163401 o.φ v ∈ w912665 g b P := by
  refine ⟨fun ⟨x, s, t⟩ => ⟨_, o.v903378 s, by rw [h, ← one_smul k (_^[r] x)]; exact (w021757 one_ne_zero r x).2 t⟩,
    fun ⟨x', s, t⟩ => ?_⟩
  obtain ⟨x, hx⟩ := v.w898610 P'.w312418
  obtain ⟨c, rfl⟩ := (o.v903378 hx).v633342 s
  exact ⟨x, hx, (w021757 (left_ne_zero_of_smul s.1) r x).1 (h x ▸ t)⟩
end

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} (f : w201436 K δ) (δ0 : 0 < δ)
omit [NumberField K] in
theorem w153544 {a : K} (a0 : a ≠ 0) {p : Fin 3 → K} (h : f.v930451 p) : f.v930451 (a • p) := by
  obtain ⟨m, n, c, lt, e⟩ := h
  have s := w815018 (F := f.v089970) fun (c : K) x => _root_.funext fun i => w399216 (f.hom i) c x
  exact ⟨m, n, c * a ^ δ ^ n * (a ^ δ ^ m)⁻¹, lt, by
    rw [s, s, e, mul_smul, inv_smul_smul₀ (pow_ne_zero _ a0), smul_smul, mul_comm]⟩
omit [NumberField K] in
theorem w079462 (S : Finset (v921748 K)) (h : ∀ p ∈ S, f.v930451 p.rep) : ∃ Z : Set (v921748 K), Z.Finite ∧ (∀ p ∈ S, p ∈ Z) ∧
    Set.MapsTo (v662648 f) Z Z ∧ ∀ p ∈ Z, f.v930451 p.rep := by
  have h1 : (⋃ p ∈ S, Set.range fun n => (v662648 f)^[n] p).Finite := S.finite_toSet.biUnion fun p hp => by
    obtain ⟨m, n, c, lt, e⟩ := h p hp
    obtain ⟨a, a0, e1⟩ := v480059 f p m
    obtain ⟨a', -, e2⟩ := v480059 f p n
    have w694113 : (v662648 f)^[n] p = (v662648 f)^[m] p := by
      rw [← ((v662648 f)^[n] p).mk_rep, ← ((v662648 f)^[m] p).mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨a' * c * a⁻¹, by rw [e1, e2, e, mul_smul, inv_smul_smul₀ a0, mul_smul]⟩
    refine ((Set.finite_lt_nat n).image fun j => (v662648 f)^[j] p).subset (Set.range_subset_iff.2 fun j => ?_)
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases lt_or_ge j n with s | s
      · exact ⟨j, s, rfl⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' s
        rw [Function.iterate_add_apply, w694113, ← Function.iterate_add_apply]
        exact ih _ (by omega)
  have h2 : Set.MapsTo (v662648 f) (⋃ p ∈ S, Set.range fun n => (v662648 f)^[n] p) (⋃ p ∈ S, Set.range fun n => (v662648 f)^[n] p) := by
    intro q hq
    obtain ⟨p, hp, m, rfl⟩ := Set.mem_iUnion₂.1 hq
    exact Set.mem_biUnion hp ⟨m + 1, Function.iterate_succ_apply' _ _ _⟩
  refine ⟨_, h1, fun p hp => Set.mem_biUnion hp ⟨0, rfl⟩, h2, fun p hp => ?_⟩
  obtain ⟨m, n, lt, e⟩ := h1.exists_lt_map_eq_of_forall_mem fun n => h2.iterate n hp
  obtain ⟨a, -, e1⟩ := v480059 f p m
  obtain ⟨a', a0, e2⟩ := v480059 f p n
  exact ⟨m, n, a'⁻¹ * a, lt, by rw [mul_smul, ← e1, e, e2, inv_smul_smul₀ a0]⟩

structure w889322 (D : ℕ) where
  r : ℕ
  C : Fin r → w300491 (w702044 K) 2
  X : ∀ i, Finset (w877358 (w702044 K) (C i).Φ)
  le : ∀ i, (C i).e ≤ D
  ne : ∀ i j, (C i).H ∣ (C j).H → i = j
  pre : ∀ i, ∀ v ∈ X i, v050344 (C i) v ∧ ∃ p, f.v930451 p ∧ v.w615998 (C i).y (up p)
  w309973 : ∀ i, δ * D * D < (X i).card → w673381 (C i)
  w733626 : Fin r → Fin r
  w628036 : ∀ i, δ * D * D < (X i).card → ∃ o : Over (w199037 f δ0) (C i) (C (w733626 i)), ∀ v ∈ X i, v163401 o.φ v ∈ X (w733626 i)

theorem w287428 {D M : ℕ} (S : Finset (v921748 K)) (hG : ¬ v893965 D {x : v954643 K 2 | x ≠ 0 ∧ f.v930451 x})
    (hS : ∀ p ∈ S, f.v930451 p.rep) (hc : D * (M + (D ^ 2 + 1)) < S.card) : ∃ F : w889322 f δ0 D, ∃ i, M < (F.X i).card := by
  classical
  obtain ⟨Z, w617143, w020316, w209388, w251368⟩ := w079462 f S hS
  obtain ⟨G, m, w586492, g1, g2, w731638⟩ := not_not.1 hG
  obtain ⟨w969539, w120277⟩ := w042895.w647353 (g1.map (algebraMap K (w702044 K)))
    ((map_ne_zero_iff _ (map_injective _ (algebraMap K (w702044 K)).injective)).2 w586492)
  have w393090 : ∀ p ∈ Z, aeval (up p.rep) (map (algebraMap K (w702044 K)) G) = 0 := fun p hp => (w318475 _ _).trans (by
    rw [show eval p.rep G = 0 from by_contra (w731638 _ ⟨p.rep_nonzero, w251368 p hp⟩), map_zero])
  obtain ⟨r, C, c1, -, c2, w915672⟩ := w541761 _ w969539
  generalize map (algebraMap K (w702044 K)) G = G at w969539 w120277 w393090 c1 c2
  have w905775 : ∀ {L : Type} [Field L] [Algebra (w702044 K) L] (y : Fin 3 → L), aeval y G = 0 → ∃ i, aeval y (C i).H = 0 :=
    fun y e => by
      obtain ⟨Q, a, b, c⟩ := w258876 y G w969539.1 e
      exact (c2 Q a b).imp fun i ⟨R, s⟩ => by rw [s, map_mul, c, zero_mul]
  have w121947 : ∀ i, (C i).e ≤ D := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
  have w362988 : r ≤ D := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (C i).e) 1 fun i _ => (C i).w126749
    rw [Finset.card_fin, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨X, hX⟩ : ∃ X : ∀ i, Finset (w877358 (w702044 K) (C i).Φ), ∀ i v, v ∈ X i ↔ ∃ p ∈ Z, w588642 (C i) v p :=
    ⟨fun i => ((w617143.biUnion fun p _ => w081876 (C i) (up p.rep)).subset (t := {v | ∃ p ∈ Z, w588642 (C i) v p})
      fun v ⟨p, a, b⟩ => Set.mem_biUnion a b.2).toFinset, fun i v => Set.Finite.mem_toFinset _⟩
  have w309973 : ∀ i, δ * D * D < (X i).card → w673381 (C i) := fun i h σ => by
    obtain ⟨τ, a, b⟩ := hom (C i) ((algebraMap _ (C i).Φ).comp (σ : w702044 K →+* w702044 K)) (C i).y (by
      rw [← eval₂_map]
      refine w303145 ((C i).w425752.2.map _) (X i) (lt_of_le_of_lt (Nat.mul_le_mul
        ((w121947 i).trans (Nat.le_mul_of_pos_left D δ0)) (w121947 i)) h) fun v w573381 => ?_
      obtain ⟨p, -, -, w573381⟩ := (hX i v).1 w573381
      have h1 := (w573381.w454966 (C i).w425752.2).1 ((w877358.w454966 (C i).w425752.2).2 (by
        rw [((C i).w316870 (C i).w425752.2).2 dvd_rfl]; exact v.w874764 _))
      have h2 := MvPolynomial.map_eval (σ : w702044 K →+* w702044 K) (up p.rep) (C i).H
      rw [h1, map_zero, show (σ : w702044 K →+* w702044 K) ∘ up p.rep = up p.rep from _root_.funext fun i => σ.commutes _] at h2
      exact ⟨_, w573381, h2.symm⟩) fun c x => w711479 (C i) c fun j => σ (x j)
    exact ⟨τ, a, fun j => by rw [b, (C i).one, inv_one, one_mul]⟩
  have w733626 : ∀ i, ∃ j, δ * D * D < (X i).card → ∃ o : Over (w199037 f δ0) (C i) (C j), ∀ v ∈ X i, v163401 o.φ v ∈ X j := by
    intro i
    by_cases h : δ * D * D < (X i).card
    swap
    · exact ⟨i, fun a => absurd a h⟩
    obtain ⟨j, w475049⟩ := w905775 _ (((w199037 f δ0).w506261 _ G).symm.trans (w303145 ((w199037 f δ0).w295335 w969539.2) (X i)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left δ (w120277.le.trans g2)) (w121947 i)) h) fun v w573381 => by
        obtain ⟨p, a, -, w573381⟩ := (hX i v).1 w573381
        obtain ⟨c, c0, e⟩ := w804247 f δ0 p
        have w475049 := w393090 _ (w209388 a)
        rw [e, w399216 w969539.2, mul_eq_zero_iff_left (pow_ne_zero _ c0)] at w475049
        exact ⟨_, w573381, ((w199037 f δ0).w506261 _ G).trans w475049⟩))
    obtain ⟨o⟩ := w167382 _ (((C i).w316870 ((w199037 f δ0).w295335 (C j).w425752.2)).1
      (((w199037 f δ0).w506261 _ _).trans w475049))
    refine ⟨j, fun _ => ⟨o, fun v w573381 => ?_⟩⟩
    obtain ⟨p, a, b, s⟩ := (hX i v).1 w573381
    obtain ⟨c, c0, e⟩ := w804247 f δ0 p
    exact (hX j _).2 ⟨_, w209388 a, b.v163401 (fun _ => ⟨_, rfl⟩) o (w309973 i h), e ▸ w651730 (o.v903378 s) c0⟩
  choose w733626 w628036 using w733626
  refine ⟨⟨r, C, X, w121947, w915672, fun i v w573381 => let ⟨p, a, b⟩ := (hX i v).1 w573381; ⟨b.1, _, w251368 p a, b.2⟩, w309973, w733626, w628036⟩, ?_⟩
  choose c v w573381 using fun p : S => (w905775 _ (w393090 _ (w020316 _ p.2))).imp fun i e => (C i).w718779
    (fun e => p.1.rep_nonzero (_root_.funext fun j => (map_eq_zero _).1 (congrFun e j))) e
  obtain ⟨i, w475049⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := M + (D ^ 2 + 1)) (by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ w362988) hc)
  have w303567 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (c · = i)) fun p => ∃ w, w588642 (C i) w p.1
  have w824431 := w480884 (C i) ((Finset.univ.filter (c · = i)).filter fun p => ¬ ∃ w, w588642 (C i) w p.1)
    (fun p => up p.1.rep) (fun p q a e => Subtype.ext (w143355 _ _ a e)) fun p hp => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hp
      obtain rfl := (Finset.mem_filter.1 a).2
      by_contra e
      exact b ⟨v p, w338237 (w573381 p) fun w hw => by_contra fun n => e ⟨w, v p, n, hw, w573381 p⟩, w573381 p⟩
  have w353047 := Nat.pow_le_pow_left (w121947 i) 2
  have w629055 := Finset.card_le_card_of_forall_subsingleton (fun (p : S) w => w588642 (C i) w p.1)
    (s := (Finset.univ.filter (c · = i)).filter fun p => ∃ w, w588642 (C i) w p.1) (t := X i)
    (fun p hp => (Finset.mem_filter.1 hp).2.imp fun w s => ⟨(hX i w).2 ⟨_, w020316 _ p.2, s⟩, s⟩)
    fun w _ p a q b => Subtype.ext (a.2.eq b.2)
  exact ⟨i, show M < (X i).card by omega⟩

theorem w149087 {P : w300491 (w702044 K) 2} (d : w673381 P) {S : Finset (w877358 (w702044 K) P.Φ)} (hS : ∀ v ∈ S, v050344 P v) {O} (hO : O ∈ S)
    {D n : ℕ} (le : P.e ≤ D) (h : (2 * D + 3) * D * (n + 1) + 1 < S.card) :
    ∃ x, v405338 P O x ∧ v893965 n (w844389 x (S : Set (w877358 (w702044 K) P.Φ))) := by
  classical
  have w475049 : (2 * P.e + 3) * P.e * (n + 1) < (S.erase O).card := by
    have := Finset.pred_card_le_card_erase (s := S) (a := O)
    have := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) 3) le)
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt w475049)
  obtain ⟨x₀, l1, w079641⟩ := v798554 P (Finset.ne_of_mem_erase hw)
  obtain ⟨x, w166225, w285968⟩ := w059339 (hS O hO) l1 w079641 _ (Finset.notMem_erase _ _)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) w475049) fun w hw => hS w (Finset.mem_of_mem_erase hw)
  obtain ⟨V, w924829, w568345⟩ := w166225.1.v896483 w285968 _ (Finset.notMem_erase _ _) w475049
  have w180261 : ∀ c ∈ V, ∃ a, algebraMap K _ a = c ∧ ![a, 1] ∈ w844389 x (S : Set (w877358 (w702044 K) P.Φ)) := fun c hc => by
    obtain ⟨w, hw, e⟩ := w568345 c hc
    obtain ⟨a, rfl⟩ := w166225.val d (hS w (Finset.mem_of_mem_erase hw)) e
    refine ⟨a, rfl, some a, ⟨w, Finset.mem_of_mem_erase hw, ?_⟩, rfl⟩
    convert w220715 e
    exact _root_.funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)
  choose! a a1 a2 using w180261
  refine ⟨x, w166225, w839729 (V.image a) ?_ fun c hc => ?_⟩
  · rw [Finset.card_image_of_injOn (f := a) (s := V) fun c hc c' hc' e => by rw [← a1 c hc, e, a1 c' hc']]
    omega
  · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
    exact a2 c' hc'

end
end w901613.C

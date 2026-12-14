import P.M55910
import P.M58825

set_option autoImplicit false
noncomputable section
namespace w056784.A
open w810138 MvPolynomial w299695 w299695.U.w980537
open w228282.w642562 (ht w022064)

theorem w933407 {α β : Type} {s : Set α} (hs : s.Finite) (f : α → Set β) {b : ℕ} (h : ∀ a ∈ s, (f a).ncard ≤ b) :
    (⋃ a ∈ s, f a).ncard ≤ s.ncard * b := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | insert ha hs ih =>
    rw [Set.biUnion_insert, Set.ncard_insert_of_notMem ha hs, add_mul, one_mul, add_comm]
    exact (Set.ncard_union_le _ _).trans (add_le_add (h _ (.inl rfl)) (ih fun a m => h a (.inr m)))

theorem solve {Z x : ℝ} {a m β : ℕ} (w512847 : 2 ≤ Z) (hm : 0 < m) (h : Z ^ (2 * m * (4 * a * m + β + 1)) < x) :
    (Z + a * Real.log (x + β)) ^ m < x := by
  have x1 : 1 ≤ x := (one_le_pow₀ (by linarith)).trans h.le
  obtain ⟨r, w575353, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ (2 * m) = x :=
    ⟨x ^ (((2 * m : ℕ) : ℝ)⁻¹), by positivity, Real.rpow_inv_natCast_pow (by linarith) (by omega)⟩
  rw [mul_comm, pow_mul] at h
  have h1 := lt_of_pow_lt_pow_left₀ _ w575353 h
  have h2 : ((4 * a * m + β : ℕ) : ℝ) + 1 ≤ Z ^ (4 * a * m + β) :=
    le_trans (by exact_mod_cast Nat.lt_two_pow_self) (pow_le_pow_left₀ zero_le_two w512847 _)
  push_cast at h2
  have p1 : (0 : ℝ) ≤ 4 * a * m := by positivity
  have p2 : (0 : ℝ) ≤ β := by positivity
  have h3 : Z + 4 * a * m + β < r := by rw [pow_succ] at h1; nlinarith
  have h4 : r ≤ r ^ (2 * m) := le_self_pow₀ (by linarith) (by omega)
  have h5 : Real.log (r ^ (2 * m) + β) ≤ (2 * m : ℕ) * (2 * r) := by
    refine (Real.log_le_log (by linarith) (y := (2 * r) ^ (2 * m)) ?_).trans ?_
    · have : (2 : ℝ) ≤ 2 ^ (2 * m) := le_self_pow₀ one_le_two (by omega)
      rw [mul_pow]; nlinarith
    · rw [Real.log_pow]; gcongr; exact Real.log_le_self (by linarith)
  rw [pow_mul] at h5 x1 ⊢
  have := Real.log_nonneg (show 1 ≤ (r ^ 2) ^ m + β by linarith)
  refine pow_lt_pow_left₀ ?_ (by positivity) hm.ne'
  have w911673 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg a)
  push_cast at w911673
  nlinarith

theorem w574571.v585129 {ι : Type} [Fintype ι] {a : ι → ℂ} {d : ℕ} {H : ℝ} (h : w574571 a d H) : (2 : ℝ) ≤ d + H + 2 := by
  obtain ⟨k, _, y, -, -, h⟩ := h
  have : 0 ≤ ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) d]
theorem w574571.v189870 {μ : ℕ} {a : Fin μ → ℂ} {d : ℕ} {H : ℝ} (h : w574571 a d H) (t : ℕ) :
    w574571 (Fin.cons (t : ℂ) a : Fin (μ + 1) → ℂ) d (H + Real.log t) := by
  obtain ⟨k, _, y, h1, h2, h3⟩ := h
  refine ⟨k, ‹_›, Fin.cons t y, h1, fun i => by refine Fin.cases (by simp) h2 i, ?_⟩
  have := Height.logHeight₁_sum_le (Finset.range t) fun _ => (1 : k)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one, mul_zero, add_zero,
    NumberField.totalWeight_eq_finrank] at this
  rw [ht, Fin.sum_univ_succ, add_div, add_comm]
  exact add_le_add h3 (div_le_of_le_mul₀ (Nat.cast_nonneg _) (Real.log_natCast_nonneg t) (this.trans_eq (mul_comm _ _)))

variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}
theorem w731071 {μ : Type} [Fintype μ] {R : ℕ} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)} (h : w294455 R 𝒢) (K : Subfield ℂ) (a : μ → K) :
    w981314 Y θ K R (v996760 Y θ 𝒢 fun i => (a i : ℂ)) := by
  let φ : MvPolynomial (μ ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ K := aeval (Sum.elim (fun i => C (a i)) X)
  have ev : ∀ (x : κ → ℂ) F, eval x (map (algebraMap K ℂ) (φ F)) = aeval (Sum.elim (fun i => (a i : ℂ)) x) F := fun x F => by
    rw [eval_map, ← aeval_def]
    exact (comp_aeval_apply _ (aeval x : MvPolynomial κ K →ₐ[K] ℂ).toRingHom.toIntAlgHom F).trans
      (congrArg (aeval · F) (_root_.funext fun o => by cases o <;> simp <;> rfl))
  refine ⟨(fun F => map (algebraMap K ℂ) (φ F)) '' 𝒢, Set.forall_mem_image.2 fun F hF => ⟨?_, fun m => by
    rw [coeff_map]; exact Subtype.coe_prop _⟩, by simp only [v996760, Set.forall_mem_image, ev]⟩
  obtain ⟨h1, k, h2⟩ := h F hF
  have dg : F.totalDegree ≤ R := (Finset.sup_mono (support_map_of_injective F (RingHom.injective_int (algebraMap ℤ ℂ))).ge).trans
    (w681898.w203377 (P := map (algebraMap ℤ ℂ) F) fun t ρ u v => by rw [eval_map, ← aeval_def]; exact h1 t ρ u v)
  refine ⟨min k R, min_le_right _ _, IsHomogeneous.map ?_ _⟩
  rw [F.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have e : ∑ i, m (.inr i) = k := by
    rw [← h2 (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  have l := (le_totalDegree hm).trans dg
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, e] at l
  rw [min_eq_left (by omega), aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type, ← e]
  simp only [Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_prod, MvPolynomial.algebraMap_apply]
  exact ((IsHomogeneous.prod _ _ _ fun i _ => isHomogeneous_X_pow i _).C_mul _).C_mul _

set_option maxHeartbeats 1600000 in
theorem all (fx : w409063) (ext : w250134.w745613) : w866334 := by
  intro A κ _ Y θ 𝒯 w060384 sp w632472 ζ R c w097175 hS hR hn hc hY ex mono deg pt
  classical
  obtain ⟨n1, w570428, -, w809400, w888237⟩ := fx.w398042 A Y _ (fx.w602140 _ _ _ _ _ w097175).1
  obtain ⟨⟨-, w415444⟩, w042049, -⟩ := fx.w913482 _ _ _ _ _ _ _ _ _ w097175 hS
  have w342685 : IsAlgClosed F.w340002 := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have qc : (F.w340002 : Set ℂ).Countable := Algebraic.countable ℚ ℂ |>.mono fun x h => mem_algebraicClosure_iff.1 h
  have w492105 := (hS.sub Y hS.top).2
  have w578255 : ∀ {W S}, IsLeast {S | w060384 S ∧ W ⊆ S} S → F.w316019 Y (F.w357546 θ) w060384 W = F.dim Y (F.w357546 θ) S - F.dim Y (F.w357546 θ) W :=
    fun {W S} h => by
      have : IsLeast {n | ∃ S, w060384 S ∧ W ⊆ S ∧ F.dim Y (F.w357546 θ) S = n} (F.dim Y (F.w357546 θ) S) := ⟨⟨S, h.1.1, h.1.2, rfl⟩, by
        rintro _ ⟨T, a, b, rfl⟩; exact w809400 _ _ (h.2 ⟨a, b⟩)⟩
      rw [F.w316019, this.csInf_eq]
  have w632731 : ∀ {W T}, F.w989219 Y (F.w357546 θ) W → w060384 T → W ⊆ T →
      F.w316019 Y (F.w357546 θ) w060384 W ≤ F.dim Y (F.w357546 θ) T - F.dim Y (F.w357546 θ) W := fun a b c => by
    obtain ⟨S, h⟩ := w415444 _ a
    have := w809400 _ _ (h.2 ⟨b, c⟩)
    rw [w578255 h]; omega
  have w641148 : ∀ (P : Set A → Prop) W, P W → (∀ W, P W → F.w989219 Y (F.w357546 θ) W) → ∃ W', P W' ∧ ∀ W'', P W'' → ¬ W' ⊂ W'' :=
    fun P W h s => by
      have w236842 : BddAbove {n | ∃ W, P W ∧ F.dim Y (F.w357546 θ) W = n} := ⟨F.dim Y (F.w357546 θ) Y, by
        rintro _ ⟨W, w, rfl⟩; exact w809400 _ _ (by obtain ⟨T, -, e⟩ := (s W w).1; exact fun _ h => (e.le h).1)⟩
      obtain ⟨W', w, e⟩ := Nat.sSup_mem (by exact ⟨_, W, h, rfl⟩) w236842
      exact ⟨W', w, fun W'' a b => ((w888237 _ (s _ w)).2 _ (s _ a) b).not_ge (e ▸ le_csSup w236842 ⟨_, a, rfl⟩)⟩
  have w347891 : ∀ {V W S}, F.w061664 Y (F.w357546 θ) w060384 V W → IsLeast {S | w060384 S ∧ W ⊆ S} S → w686899 Y θ (V ∩ S) W := fun h l =>
    ⟨⟨h.1, Set.subset_inter h.2.1 l.1.2⟩, fun W' a b => by_contra fun z => by
      have w456038 := h.2.2 W' a.1 ⟨b, z⟩ fun _ m => (a.2 m).1
      have w475049 := w632731 a.1 l.1.1 fun _ m => (a.2 m).2
      have w303567 := (w888237 _ h.1).2 _ a.1 ⟨b, z⟩
      rw [w578255 l] at w456038; omega⟩
  have c0 : 65536 ≤ c := le_trans hR hc
  have w450000 := w836429 (Fintype.card κ)
  have hE := w699329 fx w097175 (hS.sub Y hS.top).1 (le_trans (by omega) (Nat.le_self_pow (show c ≠ 0 by omega) (c + 2)))
    ((deg c).2 Y hS.top hY)
  have w601501 : Le 5 c (w219224 (Fintype.card κ)) := by
    have := hn.trans hc
    exact Le.mul (Le.pow .v952775 (Le.mul (Le.add (.v570375 this) .v952775) (Le.add (.v570375 this) .v952775)))
      (Le.pow (Le.add (.v570375 this) .v952775) .v952775)
  have w144888 := fun W => @w145985 A κ _ Y θ 𝒯 fx w097175 W
  have co := fun δ => @w956071 A κ _ Y θ 𝒯 fx w097175 _ δ hE
  have sl := fun W => @slice A κ _ Y θ 𝒯 fx ext w097175 w492105 W
  obtain ⟨β, w591022, w704652, w113818⟩ : ∃ β, Le 9 c β ∧ ((c + 2) ^ c) ^ w219224 (Fintype.card κ) + 1 ≤ β ∧ c + 2 ≤ β :=
    ⟨_ + (c + 2), Le.add (Le.add (Le.pow (Le.pow (Le.add (.v570375 le_rfl) .v952775) (.v570375 le_rfl)) w601501.mono) .v952775)
      (Le.add (.v570375 le_rfl) .v952775), Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  generalize ((c + 2) ^ c) ^ w219224 (Fintype.card κ) = b at co w704652
  generalize w219224 (Fintype.card κ) = k at w450000 w601501 w144888 co sl
  have w456038 : k ≠ 0 := by rintro rfl; simp at w450000
  have w665068 : ∀ {u}, β ≤ u → β ≤ u ^ k := fun h => h.trans (Nat.le_self_pow w456038 _)
  have ub : ∀ N, β ≤ (N + β) ^ c ∧ (N + 2) ^ c ≤ (N + β) ^ c := fun N =>
    ⟨(Nat.le_add_left _ _).trans (Nat.le_self_pow (by omega) _), Nat.pow_le_pow_left (by omega) _⟩
  have w151749 : ∀ {V}, w981314 Y θ Set.univ R V → ∀ N, let 𝒞 := ⋃ T ∈ {S | w060384 S ∧ w632472 S N}, {W | w686899 Y θ (V ∩ T) W}
      𝒞.Finite ∧ 𝒞.ncard ≤ (N + β) ^ c * (((N + β) ^ c) ^ k) ^ k ∧
        ∀ W ∈ 𝒞, F.w989219 Y (F.w357546 θ) W ∧ w992178 θ (F.dim Y (F.w357546 θ) W) ((((N + β) ^ c) ^ k) ^ k) W := fun {V} hV N => by
    have u := ub N
    have := w665068 u.1
    have h := fun T (h : T ∈ {S | w060384 S ∧ w632472 S N}) => co _ (by omega) (by omega) (w767070 (w281881 hV (by omega))
      (w144888 T (hS.sub T h.1).1 (by omega) (w992178.mono ((deg N).2 T h.1 h.2) u.2)))
    refine ⟨(hS.fin N).biUnion fun T h => (w570428 _ (n1 _ _ (hV.v417229 subset_rfl) (hS.sub T h.1).1.1)).1,
      (w933407 (hS.fin N) _ fun T t => (h T t).1).trans (Nat.mul_le_mul_right _ ((deg N).1.trans u.2)), fun W hW => ?_⟩
    obtain ⟨T, t, w⟩ := Set.mem_iUnion₂.1 hW
    exact ⟨w.1.1, (h T t).2 W w⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 8 * (c * (k * k * k * k * 4)) + 2 * β + 2 + c := ⟨_, rfl⟩
  have main : ∀ i μ, μ + i ≤ E 1 R → ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), w294455 R 𝒢 → ∀ a d (H : ℝ), w574571 a d H →
      Module.finrank ℂ (Submodule.span ℂ (θ '' v996760 Y θ 𝒢 a)) < i → ∀ W S, F.w061664 Y (F.w357546 θ) w060384 (v996760 Y θ 𝒢 a) W →
      IsLeast {S | w060384 S ∧ W ⊆ S} S → ∃ N : ℕ, (N : ℝ) ≤ (d + H + 2) ^ γ ^ 3 ^ i ∧ w632472 S N := by
    intro i
    induction i with
    | zero => exact fun _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ i ih =>
    intro μ hμ 𝒢 h𝒢 a d H ha hi W S hW hl
    have w749787 := w574571.v585129 ha
    have w331914 : 0 < γ := by omega
    obtain hw | ⟨w, hw⟩ : F.dim Y (F.w357546 θ) W = 0 ∨ ∃ w, F.dim Y (F.w357546 θ) W = w + 1 :=
      (Nat.eq_zero_or_pos _).imp id fun h => ⟨_, (Nat.sub_add_cancel h).symm⟩
    · obtain ⟨T, t1, t2⟩ := (w731071 (Y := Y) (θ := θ) h𝒢 F.w340002 fun i => ⟨a i, by
        obtain ⟨k, _, y, -, e, -⟩ := ha
        exact mem_algebraicClosure_iff.2 (e i ▸ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap)⟩).v417229 subset_rfl
      obtain ⟨p, hp, hg⟩ := (fx.w508321 _ _ _ _ _ w097175).1 W _ hW.1 qc
      have w864074 := (hg hp).1
      obtain ⟨l1, w079641⟩ := (fx.w508321 _ _ _ _ _ w097175).2 w492105 _ w342685 p w864074
      obtain ⟨w166225, w285968⟩ := w042049 _ w342685 p w864074
      have e : W = F.v807956 Y θ F.w340002 p := by_contra fun z => by
        have w456038 := hW.2.2 _ l1 (hg.ssubset_of_ne z) fun τ h => t2.ge ⟨h.1, fun f m => h.2 f (t1 m) ((t2.le (hW.2.1 hp)).2 f m)⟩
        have w475049 := (w888237 _ hW.1).2 _ l1 (hg.ssubset_of_ne z)
        rw [w285968 W hp hg, w285968 _ (hg hp) subset_rfl] at w456038; omega
      obtain rfl : S = sp p := (hl.2 ⟨(hS.least p w864074).1.1, hg.trans w166225⟩).antisymm ((hS.least p w864074).2 ⟨hl.1.1, hl.1.2 hp⟩)
      obtain ⟨N, a1, a2⟩ := pt μ ((Nat.le_add_right _ _).trans hμ) 𝒢 (fun F m => ⟨w172116 (h𝒢 F m).1 (w633640 1 R), (h𝒢 F m).2⟩)
        a d H ha p (hW.2.1 hp) (fun i => by
          by_cases z : θ p i.2 = 0
          · simp only [w022064, z, div_zero]; exact isAlgebraic_zero
          by_contra u
          have := ((w079641 i.2 z).2 1).2 ⟨fun _ => i.1, algebraicIndependent_unique_type_iff.2
            (Transcendental.algebraicClosure u)⟩
          rw [← e, hw] at this; omega) (by
          rintro ⟨W', w247127, w187560, w850106, w392929, w705478⟩
          obtain ⟨U, u1, w780697⟩ := (w570428 _ (n1 _ _ hW.1.1 w247127.1)).2.le ⟨hp, w187560⟩
          have w991243 : W ⊆ U := by_contra fun z => by
            have := (w888237 _ u1.1.1).2 _ hW.1 ⟨fun _ m => (u1.1.2 m).1, z⟩
            omega
          have w456038 := hW.2.2 W' w247127 ⟨fun _ m => (u1.1.2 (w991243 m)).2, fun z => by have := w809400 _ _ z; omega⟩ w850106
          obtain ⟨q, hq, hg'⟩ := (fx.w508321 _ _ _ _ _ w097175).1 W' _ w247127 qc
          have := w705478 q hq
          rw [w285968 W hp hg, (w042049 _ w342685 q (hg' hq).1).2 W' hq hg'] at w456038; omega)
      exact ⟨N, a1.trans (pow_le_pow_right₀ (by linarith) (le_trans (by omega) (Nat.le_self_pow (by positivity) γ))), a2⟩
    have hV : w981314 Y θ Set.univ R (v996760 Y θ 𝒢 a) := w731071 h𝒢 ⊤ fun i => ⟨a i, trivial⟩
    refine ⟨Nat.find (ex S hl.1.1), not_lt.1 fun lt => ?_, Nat.find_spec (ex S hl.1.1)⟩
    have w986635 := Nat.find_spec (ex S hl.1.1)
    have w544947 : ∀ N, N < Nat.find (ex S hl.1.1) → ¬ w632472 S N := fun N => Nat.find_min _
    generalize Nat.find (ex S hl.1.1) = x at lt w986635 w544947
    have w743629 := solve (a := c * (k * k * k * k * 4)) (β := β) w749787 (Nat.pow_pos (n := 3 ^ i) w331914) (lt_of_le_of_lt
      (pow_le_pow_right₀ (by linarith) (by
        have m1 : γ ≤ γ ^ 3 ^ i := Nat.le_self_pow (by positivity) γ
        rw [pow_succ 3, pow_mul]
        generalize γ ^ 3 ^ i = m at m1 ⊢
        generalize c * (k * k * k * k * 4) = α at hγ ⊢
        calc _ = m * (8 * α * m + (2 * β + 2) * 1) := by ring
          _ ≤ m * (8 * α * m + (2 * β + 2) * m) := by gcongr; omega
          _ = m * m * (8 * α + 2 * β + 2) := by ring
          _ ≤ m * m * m := by gcongr; omega
          _ = _ := by ring)) lt)
    obtain ⟨f1, f2, w207706⟩ := w151749 hV x
    have u0 := (ub x).1
    have w553964 : Real.log (((((((x + β) ^ c) ^ k) ^ k) ^ k) ^ k) ^ 4 : ℕ) = (c * (k * k * k * k * 4) : ℕ) * Real.log (x + β) := by
      simp only [← pow_mul]; push_cast; rw [Real.log_pow]; push_cast; ring
    generalize (x + β) ^ c = u at f2 w207706 u0 w553964
    have w780697 := w665068 (w665068 u0)
    have w991243 := w665068 w780697
    have w371869 := (w207706 W (Set.mem_iUnion₂.2 ⟨S, ⟨hl.1.1, w986635⟩, w347891 hW hl⟩)).2
    obtain ⟨c₀, c₁, w757149, w747348, w583709⟩ := sl W hW.1 hw (by omega) (hw ▸ w371869)
    set 𝒞 := ⋃ T ∈ {S | w060384 S ∧ w632472 S x}, {W | w686899 Y θ (v996760 Y θ 𝒢 a ∩ T) W}
    let B : Set A → Set ℂ := fun U => {t | (∀ p ∈ U, θ p c₁ = t * θ p c₀) ∧ ∃ p ∈ U, θ p c₀ ≠ 0}
    have w971503 : ∀ U, (B U).Subsingleton := fun U t ⟨a, p, m, z⟩ t' b => mul_right_cancel₀ z ((a p m).symm.trans (b.1 p m))
    have g1 : (⋃ Y' ∈ 𝒞, {U | w686899 Y θ (W ∩ Y') U}).Finite := f1.biUnion fun Y' m => (w570428 _ (n1 _ _ hW.1.1 (w207706 _ m).1.1)).1
    have g2 := w933407 f1 (fun Y' => {U | w686899 Y θ (W ∩ Y') U}) fun Y' m => (co _ (by omega) (by omega)
      (w767070 (w144888 W hW.1 (by omega) w371869) (w144888 Y' (w207706 _ m).1 (by omega) (w207706 _ m).2))).1
    have w731638 := w933407 g1 B fun U _ => (Set.ncard_le_one (w971503 U).finite).2 fun a h b h' => w971503 U h h'
    have v1 : ((u ^ k) ^ k) ^ k ≤ (((u ^ k) ^ k) ^ k) ^ k := Nat.le_self_pow w456038 _
    have v2 : (u ^ k) ^ k ≤ (((u ^ k) ^ k) ^ k) ^ k := (Nat.le_self_pow w456038 _).trans v1
    have v3 : u ≤ (((u ^ k) ^ k) ^ k) ^ k := ((Nat.le_self_pow w456038 _).trans (Nat.le_self_pow w456038 _)).trans v2
    replace f2 := f2.trans (Nat.mul_le_mul v3 v2)
    replace w747348 := w747348.trans v1
    have w490815 : 2 ≤ (((u ^ k) ^ k) ^ k) ^ k := by omega
    generalize (((u ^ k) ^ k) ^ k) ^ k = v at g2 f2 w747348 w490815 w553964
    obtain ⟨_, ⟨t, t0, rfl⟩, tb⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (t := (Nat.cast : ℕ → ℂ) '' Set.Iic (v ^ 4))
      (s := w757149 ∪ ⋃ U ∈ ⋃ Y' ∈ 𝒞, {U | w686899 Y θ (W ∩ Y') U}, B U) (by
        rw [Set.ncard_image_of_injective _ Nat.cast_injective, ← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
        refine Nat.lt_succ_of_le ((Set.ncard_union_le _ _).trans ?_)
        rw [Set.ncard_coe_finset]
        calc _ ≤ v + v * v * v * 1 := add_le_add w747348 (w731638.trans (Nat.mul_le_mul_right _ (g2.trans (Nat.mul_le_mul_right _ f2))))
          _ ≤ v * v * v + v * v * v * 1 := by gcongr; nlinarith
          _ = v * v * v * 2 := by ring
          _ ≤ v * v * v * v := by gcongr
          _ = _ := by ring) (w757149.finite_toSet.union (g1.biUnion fun U _ => (w971503 U).finite))
    obtain ⟨⟨q, w087246, w105579⟩, w462446⟩ := w583709 t
    obtain ⟨W₁, w247127, w187560, w850106, w392929⟩ := w462446 fun h => tb (.inl h)
    let 𝒢' : Set (MvPolynomial (Fin (μ + 1) ⊕ κ) ℤ) :=
      insert (X (.inr c₁) - X (.inl 0) * X (.inr c₀)) (rename (Sum.map Fin.succ id) '' 𝒢)
    have e : ∀ p, p ∈ v996760 Y θ 𝒢' (Fin.cons t a) ↔ p ∈ v996760 Y θ 𝒢 a ∧ θ p c₁ = t * θ p c₀ := fun p => by
      simp only [v996760, 𝒢', Set.mem_setOf_eq, Set.forall_mem_insert, Set.forall_mem_image, aeval_rename, Sum.elim_comp_map,
        map_sub, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, sub_eq_zero]
      exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    have p' : w294455 R 𝒢' := by
      rintro _ (rfl | ⟨F, m, rfl⟩)
      · refine ⟨w172116 (b := 2) (fun s ρ r1 r2 => ?_) (le_trans (by norm_num) hR), 1, ?_⟩
        · simp only [map_sub, map_mul, aeval_X]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]
          nlinarith [r2 (.inr c₁), mul_le_mul (r2 (.inl 0)) (r2 (.inr c₀)) (norm_nonneg _) (by linarith)]
        · exact (weightedHomogeneousSubmodule ℤ _ 1).sub_mem (isWeightedHomogeneous_X ℤ _ _)
            ((isWeightedHomogeneous_X ℤ _ _).mul (isWeightedHomogeneous_X ℤ _ _))
      · obtain ⟨h1, n, h2⟩ := h𝒢 F m
        refine ⟨fun s ρ r1 r2 => by rw [aeval_rename]; exact h1 _ ρ r1 fun i => r2 _, n, fun m' hm => ?_⟩
        obtain ⟨m₀, rfl, h₀⟩ := coeff_rename_ne_zero _ _ _ hm
        rw [← h2 h₀, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
        exact Finsupp.sum_congr fun i _ => by cases i <;> rfl
    obtain ⟨U, ⟨w802905, w538570, w179563, w413218⟩, w225275⟩ := w641148 (fun U => F.w989219 Y (F.w357546 θ) U ∧ U ⊆ v996760 Y θ 𝒢' (Fin.cons t a) ∧ W₁ ⊆ U ∧
      F.w316019 Y (F.w357546 θ) w060384 U ≤ F.w316019 Y (F.w357546 θ) w060384 W₁) W₁
      ⟨w247127, fun p m => (e p).2 ⟨hW.2.1 (w850106 p m).1, (w850106 p m).2⟩, subset_rfl, le_rfl⟩ fun _ h => h.1
    obtain ⟨T, hT⟩ := w415444 U w802905
    obtain ⟨N, a1, a2⟩ := ih (μ + 1) (by omega) 𝒢' p' _ d _ (w574571.v189870 ha t) (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge (Submodule.span_mono (Set.image_mono fun p m => ((e p).1 m).1)) fun z => w105579 (by
        have := (Submodule.span_le (p := LinearMap.ker ((LinearMap.proj c₁ : (κ → ℂ) →ₗ[ℂ] ℂ) - (t : ℂ) • LinearMap.proj c₀))).2
          (by rintro _ ⟨p, m, rfl⟩; simpa [sub_eq_zero] using ((e p).1 m).2) (z (Submodule.subset_span ⟨q, hW.2.1 w087246, rfl⟩))
        simpa [sub_eq_zero] using this))) (Nat.le_of_lt_succ hi)) U T
      ⟨w802905, w538570, fun U' a b c => not_le.1 fun z => w225275 U' ⟨a, c, w179563.trans b.1, z.trans w413218⟩ b⟩ hT
    have w237649 : N < x := by
      have w702372 := Real.log_natCast_nonneg t
      have l1 : Real.log t ≤ Real.log (v ^ 4 : ℕ) := by
        rcases t.eq_zero_or_pos with rfl | z
        · simpa using Real.log_natCast_nonneg v
        · exact Real.log_le_log (Nat.cast_pos.2 z) (Nat.cast_le.2 t0)
      exact_mod_cast (a1.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)).trans_lt w743629
    obtain ⟨Y', ⟨w223984, y2⟩, w501625⟩ := w641148 (fun Y' => (F.w989219 Y (F.w357546 θ) Y' ∧ Y' ⊆ v996760 Y θ 𝒢 a ∩ T) ∧ U ⊆ Y') U
      ⟨⟨w802905, fun p m => ⟨((e p).1 (w538570 m)).1, hT.1.2 m⟩⟩, subset_rfl⟩ fun _ h => h.1.1
    have w436532 : Y' ∈ 𝒞 := Set.mem_iUnion₂.2 ⟨T, ⟨hT.1.1, mono T N x w237649.le a2⟩, w223984, fun Z a b =>
      by_contra fun z => w501625 Z ⟨a, y2.trans b⟩ ⟨b, z⟩⟩
    have w488934 : W ⊆ Y' := by_contra fun z => tb (.inr (Set.mem_iUnion₂.2 ⟨W₁, Set.mem_iUnion₂.2 ⟨Y', w436532,
      ⟨w247127, fun p m => ⟨(w850106 p m).1, y2 (w179563 m)⟩⟩, fun Z a b => by_contra fun z' => by
        have w456038 := (w888237 _ w247127).2 _ a.1 ⟨b, z'⟩
        have w475049 := (w888237 _ a.1).2 _ hW.1 ⟨fun _ m => (a.2 m).1, fun s => z fun _ m => (a.2 (s m)).2⟩
        omega⟩, fun p m => (w850106 p m).2, w392929⟩))
    have d1 := (w888237 _ w802905).2 _ w223984.1 ⟨y2, fun z => w105579 ((e q).1 (w538570 (z (w488934 w087246)))).2⟩
    have d2 := w632731 w247127 hl.1.1 fun p m => hl.1.2 (w850106 p m).1
    have d3 := w632731 w223984.1 hT.1.1 fun p m => (w223984.2 m).2
    rw [w578255 hT] at w413218
    have w485701 : Y' ⊆ W := by_contra fun z => by
      have := hW.2.2 Y' w223984.1 ⟨w488934, z⟩ fun p m => (w223984.2 m).1
      rw [w578255 hl] at this; omega
    have w531433 := w809400 _ _ w485701
    have ST : S ⊆ T := hl.2 ⟨hT.1.1, fun p m => (w223984.2 (w488934 m)).2⟩
    refine w544947 N w237649 ((ST.antisymm (by_contra fun z => ?_)).symm ▸ a2)
    have := (w888237 _ (hS.sub S hl.1.1).1).2 _ (hS.sub T hT.1.1).1 ⟨ST, z⟩
    omega
  intro μ hμ 𝒢 h𝒢 a d H ha
  have w749787 := w574571.v585129 ha
  have w544947 := main (R + 1) μ (w938564 hR (Le.add (.v570375 hμ) (Le.add (.v570375 le_rfl) .v952775))) 𝒢 h𝒢 a d H ha
    (Nat.lt_succ_of_le ((Submodule.finrank_le _).trans (by simpa using hn)))
  have w221899 : Le 20 c (γ ^ 3 ^ (R + 1)) := by
    rw [hγ]
    repeat' first | exact Le.v570375 hc | exact Le.v570375 le_rfl | exact Le.mono w601501 (by decide) | exact Le.mono w591022 (by decide) | (apply Le.v458496; decide) | apply Le.add | apply Le.mul | apply Le.pow
  generalize γ ^ 3 ^ (R + 1) = m at w544947 w221899
  have fl := Nat.floor_le (pow_nonneg (show (0 : ℝ) ≤ d + H + 2 by linarith) m)
  have w040329 : ∀ W S, _ → _ → w632472 S ⌊(d + H + 2 : ℝ) ^ m⌋₊ := fun W S a b =>
    let ⟨N, h1, h2⟩ := w544947 W S a b; mono S N _ (Nat.le_floor h1) h2
  generalize ⌊(d + H + 2 : ℝ) ^ m⌋₊ = N at fl w040329
  obtain ⟨f1, f2, w207706⟩ := w151749 (w731071 h𝒢 ⊤ fun i => ⟨a i, trivial⟩ : w981314 Y θ Set.univ R (v996760 Y θ 𝒢 a)) N
  have w582664 := fun W (h : W ∈ {W | F.w061664 Y (F.w357546 θ) w060384 (v996760 Y θ 𝒢 a) W}) => (w415444 W h.1).elim fun S l =>
    (Set.mem_iUnion₂.2 ⟨S, ⟨l.1.1, w040329 W S h l⟩, w347891 h l⟩ : W ∈ ⋃ T ∈ {S | w060384 S ∧ w632472 S N}, {W | w686899 Y θ (v996760 Y θ 𝒢 a ∩ T) W})
  have u0 : 0 < (N + β) ^ c := Nat.pow_pos (by omega)
  refine ⟨_, ?_, f1.subset w582664, (Set.ncard_le_ncard w582664 f1).trans f2, fun W h => ⟨w992178.mono (w207706 W (w582664 W h)).2
    (Nat.le_mul_of_pos_left _ u0), (w415444 W h.1).imp fun S l => ⟨l, mono S N _ (((Nat.le_add_right _ β).trans
      (Nat.le_self_pow (by omega) _)).trans (Nat.le_mul_of_pos_right _ (by positivity))) (w040329 W S h l)⟩⟩⟩
  have h1 : (β : ℝ) + 1 ≤ (d + H + 2) ^ β := le_trans (by exact_mod_cast Nat.lt_two_pow_self) (pow_le_pow_left₀ zero_le_two w749787 _)
  have h2 : (1 : ℝ) ≤ (d + H + 2) ^ m := one_le_pow₀ (by linarith)
  have h3 : (N : ℝ) + β ≤ (d + H + 2) ^ (m + β) := by rw [pow_add]; nlinarith [Nat.cast_nonneg (α := ℝ) β]
  rw [← pow_mul, ← pow_mul, ← pow_add]
  push_cast
  refine (pow_le_pow_left₀ (by positivity) h3 _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (up (w938564 c0 (Le.mul (Le.add w221899.mono w591022.mono)
    (Le.add (.v570375 le_rfl) (Le.mul (.v570375 le_rfl) (Le.mul w601501.mono w601501.mono))))))

end w056784.A

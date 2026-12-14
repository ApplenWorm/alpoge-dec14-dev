import P.M62804

namespace w230523.N
open Matrix Module Finset

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev w729349 : Matrix n n ℤ →+* Matrix n n ℚ := (Int.castRingHom ℚ).mapMatrix

theorem w238144 : Function.Injective (w729349 (n := n)) := fun a b h => Matrix.ext fun i j => by
  simpa using congrFun (congrFun h i) j

theorem w210580 (c : ℤ) (a : Matrix n n ℤ) : w729349 (c • a) = (c : ℚ) • w729349 a := by
  rw [map_zsmul, Int.cast_smul_eq_zsmul]

theorem clear {κ : Type} [Fintype κ] (f : κ → ℚ) :
    ∃ (m : ℤ) (c : κ → ℤ), m ≠ 0 ∧ ∀ k, (c k : ℚ) = m * f k := by
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) f
  choose c hc using hm
  exact ⟨m, c, nonZeroDivisors.ne_zero m.2, fun k => by simpa using hc k⟩

theorem v761929 (W : Submodule ℚ (Matrix n n ℚ)) : ∃ e : n × n → Matrix n n ℤ, (∀ p, w729349 (e p) ∈ W) ∧
    (∀ w, w729349 w ∈ W → w = ∑ q : n × n, w q.1 q.2 • e q) ∧
    W ≤ Submodule.span ℚ (Set.range fun p => w729349 (e p)) := by
  let φ : Matrix n n ℤ →ₗ[ℤ] (Matrix n n ℚ ⧸ W) :=
    (W.mkQ.toAddMonoidHom.comp (w729349 (n := n)).toAddMonoidHom).toIntLinearMap
  have hφ : ∀ w, φ w = 0 ↔ w729349 w ∈ W := fun w => Submodule.Quotient.mk_eq_zero W
  have : IsAddTorsionFree (Matrix n n ℚ ⧸ W) := .of_module_rat _
  obtain ⟨s, hs⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
  have h2 : ∀ w, w729349 w ∈ W → w = ∑ q : n × n, w q.1 q.2 •
      (LinearMap.id - s ∘ₗ φ.rangeRestrict : _ →ₗ[ℤ] _) (single q.1 q.2 1) := fun w hw => by
    simp only [← map_smul, ← map_sum, smul_single, smul_eq_mul, mul_one]
    rw [Fintype.sum_prod_type' fun i j => single i j (w i j), ← matrix_eq_sum_single w, LinearMap.sub_apply, LinearMap.comp_apply,
      show φ.rangeRestrict w = 0 from Subtype.ext ((hφ w).2 hw), map_zero, sub_zero, LinearMap.id_apply]
  refine ⟨_, fun p => (hφ _).1 ?_, h2, fun y hy => ?_⟩
  · rw [LinearMap.sub_apply, map_sub, sub_eq_zero]
    exact (congrArg Subtype.val (LinearMap.congr_fun hs (φ.rangeRestrict _))).symm
  · obtain ⟨m, c, hm, hc⟩ := clear fun p : n × n => y p.1 p.2
    have e : w729349 (of fun i j => c (i, j)) = (m : ℚ) • y := Matrix.ext fun i j => hc (i, j)
    rw [← Submodule.smul_mem_iff _ (show (m : ℚ) ≠ 0 from Int.cast_ne_zero.2 hm), ← e, h2 (of fun i j => c (i, j)) (e ▸ W.smul_mem _ hy), map_sum]
    exact sum_mem fun p _ => by
      rw [w210580]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

structure v724991 (W : Submodule ℚ (Matrix n n ℚ)) (U : Set (Matrix n n ℤ)) (δ q : ℤ) : Prop where
  lie : ∀ a ∈ W, ∀ b ∈ W, a * b - b * a ∈ W
  w323419 : W ≤ Submodule.span ℚ {z | ∃ a ∈ W, ∃ b ∈ W, z = a * b - b * a}
  unit : ∀ u ∈ U, IsCoprime u.det q
  w831843 : ∀ u ∈ U, ∀ a, w729349 a ∈ W → ∃ b, w729349 b ∈ W ∧ ∀ i j, q ∣ (u * a - b * u) i j
  sep : ∀ r, r ∣ q → ∀ x, w729349 x ∈ W → (∀ u ∈ U, r ∣ (u * x).trace) → ∀ i j, r ∣ δ * x i j

theorem v724991.mono {W : Submodule ℚ (Matrix n n ℚ)} {U δ q} (h : v724991 W U δ q) {r} (hr : r ∣ q) :
    v724991 W (insert 1 U) δ r where
  lie := h.lie
  w323419 := h.w323419
  unit := Set.forall_mem_insert.2 ⟨by simp [isCoprime_one_left], fun u hu =>
    (h.unit u hu).of_isCoprime_of_dvd_right hr⟩
  w831843 := Set.forall_mem_insert.2 ⟨fun a ha => ⟨a, ha, by simp⟩, fun u hu a ha =>
    (h.w831843 u hu a ha).imp fun b hb => ⟨hb.1, fun i j => hr.trans (hb.2 i j)⟩⟩
  sep := fun s hs x hx hu => h.sep s (hs.trans hr) x hx fun u h => hu u (.inr h)

theorem v724991.w059037 {W : Submodule ℚ (Matrix n n ℚ)} {U δ q} (h : v724991 W U δ q) {e : n × n → Matrix n n ℤ}
    (he : W ≤ Submodule.span ℚ (Set.range fun p => w729349 (e p))) {z} (hz : w729349 z ∈ W) :
    ∃ (m : ℤ) (c : (n × n) × n × n → ℤ), m ≠ 0 ∧
      m • z = ∑ p, c p • (e p.1 * e p.2 - e p.2 * e p.1) := by
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 ((h.w323419.trans ((Submodule.span_le
    (p := Submodule.span ℚ (Set.range fun p : (n × n) × n × n => w729349 (e p.1 * e p.2 - e p.2 * e p.1)))).2 (by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      refine w264280 ?_ (he ha) (he hb)
      rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
      exact Submodule.subset_span ⟨(p, p'), by simp only [map_sub, map_mul]⟩))) hz)
  obtain ⟨m, c, hm, hc⟩ := clear f
  exact ⟨m, c, hm, w238144 (by simp only [map_sum, w210580, hc, ← hf, smul_sum, smul_smul])⟩

theorem v724991.v122109 {W : Submodule ℚ (Matrix n n ℚ)} {U δ} {l a : ℕ} (hl : l.Prime)
    (h : v724991 W U δ ((l ^ a : ℕ) : ℤ)) (hU : U.Nonempty) {z} (hz : w729349 z ∈ W) : ∃ u ∈ U, ∀ i j,
      ∃ α β, δ * z i j = α * (u * z).trace + β * (l ^ a : ℕ) := by
  obtain ⟨u, hu, hm⟩ := (measure fun u : Matrix n n ℤ =>
    Int.gcd (u * z).trace (l ^ a : ℕ)).wf.has_min U hU
  have k : ∀ t : ℤ, ∃ i, Int.gcd t (l ^ a : ℕ) = l ^ i := fun t =>
    ((Nat.dvd_prime_pow hl).1 (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right t _))).imp fun _ h => h.2
  refine ⟨u, hu, fun i j => ?_⟩
  obtain ⟨t, ht⟩ := h.sep _ (Int.gcd_dvd_right (u * z).trace _) z hz (fun v w573381 => by
    refine Dvd.dvd.trans (Int.natCast_dvd_natCast.2 ?_) (Int.gcd_dvd_left _ (l ^ a : ℕ))
    have : Int.gcd (u * z).trace (l ^ a : ℕ) ≤ Int.gcd (v * z).trace (l ^ a : ℕ) := not_lt.1 (hm v w573381)
    obtain ⟨s, hs⟩ := k (u * z).trace
    obtain ⟨s', hs'⟩ := k (v * z).trace
    rw [hs, hs'] at this ⊢
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hl.one_lt).1 this)) i j
  exact ⟨Int.gcdA (u * z).trace (l ^ a : ℕ) * t, Int.gcdB (u * z).trace (l ^ a : ℕ) * t, by
    rw [ht, Int.gcd_eq_gcd_ab]; ring⟩

theorem v537254 : ∃ c : ℕ, ∀ (W : Submodule ℚ (Matrix n n ℚ)) U δ (l a : ℕ) x (p : n × n), l.Prime →
    v724991 W U δ (l ^ a : ℕ) → U.Nonempty → w729349 x ∈ W → (∀ w, w729349 w ∈ W → ((l ^ a : ℕ) : ℤ) ∣ (w * x).trace) →
    ¬(l : ℤ) ∣ x p.1 p.2 → ((l ^ a : ℕ) : ℤ) ∣ (c.factorial * δ) ^ c := by
  by_contra! H
  choose W U δ l a x p hl h hU hx ht hp hc using H
  choose e e1 e2 w694113 using fun c => v761929 (W c)
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℤ, ∀ c, q c = (l c ^ a c : ℕ) := ⟨_, fun _ => rfl⟩
  let S : Submonoid (ℕ → ℤ) :=
    { carrier := {s | ∃ b i : ℕ, b ≠ 0 ∧ s = b * δ ^ i}
      one_mem' := ⟨1, 0, one_ne_zero, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨b, i, hb, rfl⟩ ⟨b', i', hb', rfl⟩
        exact ⟨b * b', i + i', mul_ne_zero hb hb', by push_cast; ring⟩ }
  obtain ⟨P, hP, w047994, w260135⟩ := Ideal.exists_le_prime_disjoint (Ideal.span {q}) S (Set.disjoint_left.2 (by
    rintro _ hs ⟨b, i, hb, rfl⟩
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 hs
    refine hc (b + i) (hq _ ▸ Dvd.dvd.trans ⟨t _, congrFun ht _⟩ ?_)
    rw [mul_pow]
    exact mul_dvd_mul (Dvd.dvd.pow (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (by omega) (by omega)))
      (by omega)) (pow_dvd_pow _ (by omega))))
  have key : ∀ s ∈ P, ∀ t : ℕ → ℤ, (∀ c, ∃ α β, t c = α * s c + β * q c) → t ∈ P := fun s hs t h => by
    choose α β h using h
    exact (funext h : t = α * s + β * q) ▸ add_mem (P.mul_mem_left _ hs)
      (P.mul_mem_left _ (w047994 (Ideal.mem_span_singleton_self q)))
  have w446696 : ∀ t : ℕ → ℤ, (∀ c, ((l c ^ a c : ℕ) : ℤ) ∣ t c) → t ∈ P := fun t h =>
    key 0 P.zero_mem t fun c => (h c).elim fun β e => ⟨0, β, by rw [e, hq]; ring⟩
  have w593734 : ∀ t : ℕ → ℤ, (∀ c, IsCoprime (t c) (l c ^ a c : ℕ)) → t ∉ P := fun t h ht =>
    hP.one_notMem (key t ht 1 fun c => (h c).elim fun α h => h.elim fun β e => ⟨α, β, hq c ▸ e.symm⟩)
  let ev := fun c : ℕ => (Pi.evalRingHom (fun _ : ℕ => ℤ) c).mapMatrix (m := n)
  let w733344 : (ℕ → Matrix n n ℤ) → Matrix n n (ℕ → ℤ) := fun w => of fun i j c => w c i j
  have ex : ∀ v w, (∀ c, ev c v = ev c w) → v = w := fun v w h =>
    Matrix.ext fun i j => funext fun c => congrFun (congrFun (h c) i) j
  have w942729 : ∀ c (t : ℕ → ℤ) w, ev c (t • w) = t c • ev c w := fun _ _ _ => rfl
  have tr : ∀ c v w, (v * w).trace c = (ev c v * ev c w).trace := fun c v w => by
    rw [← map_mul]
    exact AddMonoidHom.map_trace (Pi.evalRingHom (fun _ : ℕ => ℤ) c) _
  have := v202846 P (fun b hb h => Set.disjoint_left.1 w260135 h ⟨b, 0, hb, by simp⟩)
    (N := {w | ∀ c, w729349 (ev c w) ∈ W c}) (U := {u | ∀ c, ev c u ∈ U c})
    (fun a ha b hb c => by
      simp only [map_sub, map_mul]
      exact (h c).lie _ (ha c) _ (hb c)) (e := fun p => w733344 fun c => e c p) (fun p c => e1 c p)
    (fun w hw => ex _ _ fun c => by rw [map_sum]; exact e2 c _ (hw c))
    (fun z hz => by
      choose m f hm hf using fun c => (h c).w059037 (w694113 c) (hz c)
      refine ⟨m, mem_nonZeroDivisors_iff_right.2 fun t ht => funext fun c =>
        (mul_eq_zero.1 (congrFun ht c)).resolve_right (hm c), fun p c => f c p, ex _ _ fun c => ?_⟩
      rw [map_sum]
      refine (hf c).trans (sum_congr rfl fun p _ => ?_)
      rw [w942729, map_sub, map_mul, map_mul]
      rfl)
    (fun u hu => ⟨w593734 _ fun c => by
      rw [show u.det c = (ev c u).det from (Pi.evalRingHom (fun _ : ℕ => ℤ) c).map_det u]
      exact (h c).unit _ (hu c), fun a ha => by
        choose b hb hb' using fun c => (h c).w831843 _ (hu c) _ (ha c)
        refine ⟨w733344 b, hb, fun i j => w446696 _ fun c => ?_⟩
        change _ ∣ ev c (u * a - w733344 b * u) i j
        rw [map_sub, map_mul, map_mul]
        exact hb' c i j⟩)
    (fun z hz H i j => by
      choose u hu hu' using fun c => (h c).v122109 (hl c) (hU c) (hz c)
      exact (hP.mem_or_mem (key _ (H (w733344 u) hu) (δ * z i j) fun c => by
        rw [tr, hq]; exact hu' c i j)).resolve_left
          fun h => Set.disjoint_left.1 w260135 h ⟨1, 1, one_ne_zero, by simp⟩)
    (x := w733344 x) hx fun w hw => w446696 _ fun c => tr c _ _ ▸ ht c _ (hw c)
  refine w593734 (∑ r : n × n, (fun c => if p c = r then 1 else 0) * w733344 x r.1 r.2) (fun c => ?_)
    (sum_mem fun r _ => P.mul_mem_left _ (this _ _))
  simp only [Finset.sum_apply, Pi.mul_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  rw [Nat.cast_pow]
  exact (((Nat.prime_iff_prime_int.1 (hl c)).coprime_iff_not_dvd).2 (hp c)).symm.pow_right

theorem v044035 : ∃ c : ℕ, ∀ (W : Submodule ℚ (Matrix n n ℚ)) U δ q x, v724991 W U δ q → q ≠ 0 → w729349 x ∈ W →
    (∀ w, w729349 w ∈ W → q ∣ (w * x).trace) → ∀ i j, q ∣ (c.factorial * δ) ^ c * x i j := by
  obtain ⟨c, hc⟩ := v537254 (n := n)
  refine ⟨c, fun W U δ q x h hq hx ht i j => Int.natAbs_dvd_natAbs.1
    ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun l a hl ha => Int.natCast_dvd.1 ?_)⟩
  replace ha := Int.natCast_dvd.2 ha
  replace ht := fun w hw => ha.trans (ht w hw)
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
    by_cases hp : ∀ p : n × n, (l : ℤ) ∣ x p.1 p.2
    · choose y hy using hp
      obtain ⟨y, rfl⟩ : ∃ y : Matrix n n ℤ, x = (l : ℤ) • y :=
        ⟨of fun i j => y (i, j), Matrix.ext fun i j => hy (i, j)⟩
      have w702372 : (l : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hl.ne_zero
      rw [pow_succ', Nat.cast_mul] at ha ht ⊢
      rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm]
      refine mul_dvd_mul_left _ (ih y ((W.smul_mem_iff (Int.cast_ne_zero.2 w702372)).1 (w210580 _ y ▸ hx))
        (dvd_of_mul_left_dvd ha) fun w hw => (mul_dvd_mul_iff_left w702372).1 ?_)
      simpa only [mul_smul_comm, trace_smul, smul_eq_mul] using ht w hw
    · obtain ⟨p, hp⟩ := not_forall.1 hp
      exact (hc W _ δ l _ x p hl (h.mono ha) (Set.insert_nonempty _ _) hx ht hp).mul_right _

end w230523.N

import P.M00536

set_option autoImplicit false
noncomputable section
namespace w581521.w030224.X
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.w243304 w581521.L w581521.w882884.w915899
open w933418 (v921748 w940399 Eqv v261831 w277309 v083616)

open MulAction in
theorem w902978 {G : Type} [Group G] {Γ P A : Subgroup G} {𝓗 : Set G} {p : ℕ} (hp : p.Prime)
    (h : ∀ β ∈ 𝓗, (∀ γ ∈ Γ, γ * β ∈ 𝓗) ∧ ∃ γ ∈ Γ, β⁻¹ * γ * β ∉ P) {S : Finset G} (cS : S.card ≤ p + 1)
    (hS : ∀ β ∈ 𝓗, ∃ t ∈ S, t⁻¹ * β ∈ P) (d : ∀ N : Subgroup G, (N.subgroupOf Γ).Normal →
      (∀ γ ∈ Γ, γ ∈ N ↔ ∀ β ∈ 𝓗, β⁻¹ * γ * β ∈ P) → p ∣ N.relIndex Γ) (n : (A.subgroupOf Γ).Normal) (nd : ¬ p ∣ A.relIndex Γ) :
    ∀ β ∈ 𝓗, ∀ β' ∈ 𝓗, ∃ γ ∈ A, β⁻¹ * γ * β' ∈ P := fun β m β' m' => by
  classical
  let Ω : SubMulAction Γ (G ⧸ P) := ⟨QuotientGroup.mk '' 𝓗, by rintro γ _ ⟨β, b, rfl⟩; exact ⟨_, (h β b).1 γ γ.2, rfl⟩⟩
  have q : ∀ (γ : Γ) (β β' : G), γ • (β' : G ⧸ P) = β ↔ β⁻¹ * γ * β' ∈ P := fun γ β β' => by
    rw [eq_comm, mul_assoc]; exact QuotientGroup.eq
  have sub : (Ω : Set (G ⧸ P)) ⊆ (S.image (QuotientGroup.mk : G → G ⧸ P) : Finset _) := by
    rintro _ ⟨β, b, rfl⟩
    obtain ⟨t, ht, e⟩ := hS β b
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨t, ht, QuotientGroup.eq.2 e⟩)
  have : Fintype Ω := ((Finset.finite_toSet _).subset sub).fintype
  have c' : Fintype.card Ω ≤ p + 1 := (Nat.card_eq_fintype_card (α := Ω)).symm.trans_le
    ((Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans (by rw [Set.ncard_coe_finset]; exact Finset.card_image_le.trans cS))
  have k : ((toPermHom Γ Ω).ker.map Γ.subtype).subgroupOf Γ = _ := Subgroup.comap_map_eq_self_of_injective Γ.subtype_injective _
  have d := d ((toPermHom Γ Ω).ker.map Γ.subtype) (by rw [k]; infer_instance) fun γ g => by
    refine (SetLike.ext_iff.1 k ⟨γ, g⟩).trans ⟨fun a β m => (q ⟨γ, g⟩ β β).1
      (congrArg Subtype.val (DFunLike.congr_fun (show toPermHom Γ Ω ⟨γ, g⟩ = 1 from a) (⟨_, β, m, rfl⟩ : Ω))), fun a => Equiv.ext ?_⟩
    rintro ⟨_, β, m, rfl⟩
    exact Subtype.ext ((q ⟨γ, g⟩ _ _).2 (a β m))
  have := Fact.mk hp
  rw [Subgroup.relIndex, k, Subgroup.index_ker] at d
  obtain ⟨⟨_, γ, rfl⟩, o⟩ := exists_prime_orderOf_dvd_card' p d
  rw [← Subgroup.orderOf_coe] at o
  set N := A.subgroupOf Γ
  have w684781 := N.pow_index_mem γ
  have o' : orderOf (toPermHom Γ Ω (γ ^ N.index)) = p := by
    rw [map_pow, Nat.Coprime.orderOf_pow (by rw [o]; exact (Nat.Prime.coprime_iff_not_dvd hp).2 nd), o]
  generalize γ ^ N.index = g at w684781 o'
  have w093081 := Equiv.Perm.isCycle_of_prime_order (o' ▸ hp : (orderOf (toPermHom Γ Ω g)).Prime)
    (((Finset.card_le_univ _).trans c').trans_lt (by have := hp.two_le; omega))
  have one : ∀ ω ω' : Ω, g • ω = ω → g • ω' = ω' → ω = ω' := fun ω ω' a a' =>
    Finset.card_le_one.1 (show (toPermHom Γ Ω g).supportᶜ.card ≤ 1 by rw [Finset.card_compl, ← w093081.orderOf, o']; omega) ω
      (Finset.mem_compl.2 (Equiv.Perm.notMem_support.2 a)) ω' (Finset.mem_compl.2 (Equiv.Perm.notMem_support.2 a'))
  have mv : ∀ ω : Ω, ∃ a ∈ N, g • a • ω ≠ a • ω := fun ω => by_contra fun ne => by
    simp only [not_exists, not_and, not_not] at ne
    have f : g • ω = ω := by simpa using ne 1 N.one_mem
    obtain ⟨_, b, hb, rfl⟩ := ω
    obtain ⟨c, hc, w597550⟩ := (h _ hb).2
    have := one _ _ (ne _ (n.conj_mem' g w684781 ⟨c, hc⟩)) f
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
    exact w597550 ((q ⟨c, hc⟩ _ _).1 (congrArg Subtype.val (one _ _ this f)))
  obtain ⟨a, ha, u⟩ := mv ⟨_, β, m, rfl⟩
  obtain ⟨a', ha', u'⟩ := mv ⟨_, β', m', rfl⟩
  obtain ⟨i, e⟩ := w093081.exists_pow_eq u' u
  rw [← map_pow] at e
  refine ⟨(a⁻¹ * g ^ i * a').1, N.mul_mem (N.mul_mem (N.inv_mem ha) (N.pow_mem w684781 i)) ha', (q _ _ _).1 ?_⟩
  rw [mul_smul, mul_smul, inv_smul_eq_iff]
  exact congrArg Subtype.val e
theorem v498322 {G : Type} [Group G] {Γ A : Subgroup G} {p c : ℕ} (hp : p.Prime) (n : (A.subgroupOf Γ).Normal) (f : A.relIndex Γ ≠ 0)
    (h : ∀ γ ∈ Γ, γ ^ c ∈ A) (d : p ∣ A.relIndex Γ) : p ∣ c := by
  have := Fact.mk hp
  have : Finite (Γ ⧸ A.subgroupOf Γ) := Nat.finite_of_card_ne_zero f
  obtain ⟨x, o⟩ := exists_prime_orderOf_dvd_card' (G := Γ ⧸ A.subgroupOf Γ) p d
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective x
  exact o ▸ orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff (γ ^ c)).2 (h γ γ.2))

variable {n p : ℕ} {v : v921748 p}
theorem w674940 (hp : p.Prime) {q : ℚ} (h : (q : ℂ) ∈ v.V) : (q : ℂ) ∈ w254209 v := by
  have : ¬ (p : ℤ) ∣ q.den := fun ⟨k, e⟩ => (Nat.prime_iff_prime_int.1 hp).not_isUnit (q.isCoprime_num_den.isUnit_of_dvd' (w377413 (v := v) hp (by
    refine Eq.trans_lt (congrArg _ ?_) (w942729 (mul_mem (intCast_mem _ k) h) v.lt)
    rw [← mul_assoc, show (p : ℂ) * k = q.den by exact_mod_cast e.symm]
    exact_mod_cast q.den_mul_eq_num.symm)) ⟨k, e⟩)
  rw [Rat.cast_def, div_eq_mul_inv]
  exact mul_mem (intCast_mem _ _) (w617407 hp (natCast_mem _ _) (by exact_mod_cast w925854 hp this))
theorem w244083 (hp : p.Prime) {d : ℕ} (c : d.Coprime p) : (d : ℂ) ≠ 0 ∧ (d : ℂ)⁻¹ ∈ v.V := by
  have : v.V.valuation d = 1 := by
    exact_mod_cast w925854 (v := v) hp (mt Int.natCast_dvd_natCast.1 (hp.coprime_iff_not_dvd.1 c.symm))
  exact ⟨fun e => by simp [e] at this, w586507 (by simp [this])⟩
theorem w928543 (hp : p.Prime) (v : v921748 p) {x : ℂ} (h : x ∈ w340002) : ∃ j : ℕ, p ^ j * x ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 h)).exists_integral_multiple
  obtain ⟨j, a, n, rfl⟩ := WfDvdMonoid.max_power_factor d0 (Nat.prime_iff_prime_int.1 hp).irreducible
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := v.V))
  have := w389279 (show algebraMap v.V ℂ y ∈ v.V from y.2)
  rw [e, zsmul_eq_mul, Int.cast_mul, mul_right_comm, map_mul, w925854 hp n, mul_one] at this
  exact ⟨j, w586507 (by exact_mod_cast this)⟩
theorem w095070 (hp : p.Prime) {x α β : ℂ} {i j : ℤ} (h : x ∈ w340002) (a : v.V.valuation α = v.V.valuation p ^ i)
    (b : v.V.valuation β = v.V.valuation p ^ j) (l : i < j) (e : ∀ m : ℕ, ∃ z ∈ v.V, α ^ m * x = z * β ^ m) : x = 0 := by_contra fun n => by
  obtain ⟨k, u⟩ := w928543 hp v (w340002.inv_mem h)
  obtain ⟨z, w, e⟩ := e (k + 1)
  have p1 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have p0 : v.V.valuation p ≠ 0 := by simp [p1]
  have α0 : α ≠ 0 := by rintro rfl; exact zpow_ne_zero i p0 (a.symm.trans (map_zero _))
  have y : β / (α * p) ∈ v.V := w586507 (by
    rw [map_div₀, map_mul, a, b, ← zpow_add_one₀ p0, ← zpow_sub₀ p0]; exact zpow_le_one₀ (zero_lt_iff.2 p0) v.lt.le (by omega))
  refine (w942729 (mul_mem (mul_mem w (pow_mem y (k + 1))) u) v.lt).ne (Eq.trans (congrArg _ ?_) (map_one _))
  rw [div_pow, ← mul_div_assoc, ← e, mul_pow]; field_simp; ring

section
variable {G : Type} [Group G] (ν : G →* w427199 n ℂ) (S : Subring ℂ)
def K : Subgroup G where
  carrier := {g | v327689 S (ν g) ∧ v327689 S (ν g⁻¹)}
  one_mem' := by simp only [Set.mem_ofPred_eq, inv_one, map_one, and_self]; exact v327689.v122109
  mul_mem' a b := ⟨by rw [map_mul]; exact a.1.mul b.1, by rw [_root_.mul_inv_rev, map_mul]; exact b.2.mul a.2⟩
  inv_mem' a := ⟨a.2, by rw [inv_inv]; exact a.1⟩
def J (c : ℂ) : Subgroup G where
  carrier := {g | g ∈ K ν S ∧ ∃ X, v327689 S X ∧ ν g = 1 + c • X}
  one_mem' := ⟨one_mem _, 0, fun _ _ => zero_mem _, by simp⟩
  mul_mem' := fun {a b} ⟨k, X, x, e⟩ ⟨k', Y, y, e'⟩ => ⟨mul_mem k k', _, y.add (x.mul k'.1), by
    rw [map_mul, e, add_mul, one_mul, smul_add, smul_mul_assoc, ← add_assoc, ← e']⟩
  inv_mem' := fun {a} ⟨k, X, x, e⟩ => ⟨inv_mem k, _, (k.2.mul x).smul (neg_mem (one_mem _)), by
    have : ν a⁻¹ * (1 + c • X) = 1 := by rw [← e, ← map_mul, inv_mul_cancel, map_one]
    rw [mul_add, mul_one, mul_smul_comm] at this
    rw [neg_one_smul, smul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, this]⟩
variable {ν S} {a c : ℂ} {g η : G}
theorem w227829 (m : c ∈ S) (x : v327689 S (a • ν η)) (y : v327689 S (a • ν η⁻¹)) (h : g ∈ J ν S (a * a * c)) : η * g * η⁻¹ ∈ J ν S c := by
  have k : ∀ g ∈ J ν S (a * a * c), ∃ X, v327689 S X ∧ ν (η * g * η⁻¹) = 1 + c • X := fun g ⟨_, X, z, e⟩ => ⟨_, (x.mul z).mul y, by
    rw [map_mul, map_mul, e, mul_add, add_mul, mul_one, ← map_mul, mul_inv_cancel, map_one]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm c]⟩
  obtain ⟨X, z, e⟩ := k g h
  obtain ⟨Y, z', e'⟩ := k _ (inv_mem h)
  exact ⟨⟨e ▸ v327689.v122109.add (z.smul m), by rw [conj_inv, e']; exact v327689.v122109.add (z'.smul m)⟩, X, z, e⟩
theorem w073691 (m : c ∈ S) (k : η ∈ K ν S) (h : g ∈ J ν S c) : η * g * η⁻¹ ∈ J ν S c :=
  w227829 m (k.1.smul (one_mem S)) (k.2.smul (one_mem S)) (by rwa [one_mul, one_mul])
theorem w449225 (m : a ∈ S) : J ν S (c * a) ≤ J ν S c := fun _ ⟨k, X, x, e⟩ => ⟨k, _, x.smul m, by rw [e, smul_smul]⟩
theorem w751805 (m : c ∈ S) (h : g ∈ J ν S (c * p)) : g ^ p ∈ J ν S (c * p * p) := by
  obtain ⟨k, X, x, e⟩ := h
  have : ∀ j : ℕ, ∃ Y, v327689 S Y ∧ ν (g ^ j) = 1 + (c * p * j) • X + (c * p) ^ 2 • Y := fun j => by
    induction j with
    | zero => exact ⟨0, fun _ _ => zero_mem _, by simp⟩
    | succ j ih =>
      obtain ⟨Y, y, f⟩ := ih
      refine ⟨_, ((x.mul x).smul (natCast_mem S j)).add (y.mul k.1), ?_⟩
      rw [pow_succ, map_mul, f, add_mul, smul_mul_assoc _ Y]; generalize Y * ν g = Z; rw [e]
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; push_cast; module
  obtain ⟨Y, y, f⟩ := this p
  exact ⟨pow_mem k p, _, x.add (y.smul m), by rw [f]; module⟩
theorem w042926 (h : g ∈ J ν S p) (j : ℕ) : g ^ p ^ j ∈ J ν S (p ^ j) := w449225 (natCast_mem S p) (by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [pow_succ p, pow_mul, pow_succ]; exact w751805 (pow_mem (natCast_mem S p) j) ih)
theorem w194628 (hp : p.Prime) (k : g ∈ K ν v.V.toSubring) (r : v327689 (w254209 v) (ν g)) : ∃ N, 0 < N ∧ g ^ N ∈ J ν v.V.toSubring p := by
  have := Fact.mk hp
  have s : ∀ m : ℕ, v327689 (w254209 v) (ν (g ^ m)) := fun m => by
    induction m with
    | zero => rw [pow_zero, map_one]; exact v327689.v122109
    | succ m ih => rw [pow_succ, map_mul]; exact ih.mul r
  choose z y hy e using fun m i j => show ∃ k : ℤ, ∃ y ∈ v.V, _ = k + p * y from s m i j
  obtain ⟨a, b, l, f⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := fun m i j => (z m i j : ZMod p)) fun _ => Set.mem_univ _
  choose w hw using fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 (congrFun₂ f i j)
  refine ⟨b - a, Nat.sub_pos_of_lt l, pow_mem k _, _, (pow_mem k a).2.mul (N := of fun i j => w i j + y b i j - y a i j)
    fun i j => sub_mem (add_mem (intCast_mem _ _) (hy ..)) (hy ..), ?_⟩
  rw [← mul_smul_comm, show (p : ℂ) • of _ = ν (g ^ b) - ν (g ^ a) from Matrix.ext fun i j => ?_, mul_sub, ← map_mul, ← map_mul,
    inv_mul_cancel, map_one, add_sub_cancel]
  · exact congrArg ν (eq_inv_mul_of_mul_eq (by rw [← pow_add, Nat.add_sub_cancel' l.le]))
  · have : (z b i j : ℂ) - z a i j = p * w i j := by exact_mod_cast hw i j
    rw [Matrix.sub_apply, e, e]
    show (p : ℂ) * (_ - _) = _
    linear_combination -this
end

variable {E E' : w427199 n ℂ} (i : E' * E = 1)
include i
theorem v510590 (X : w427199 n ℂ) (l : Fin n → ℂ) (x y) : (E' * (E * diagonal l * E' * X) * E) x y = l x * (E' * X * E) x y := by
  rw [← diagonal_mul]; simp only [← mul_assoc, i, one_mul]
theorem v054026 (X : w427199 n ℂ) (l : Fin n → ℂ) (x y) : (E' * (X * (E * diagonal l * E')) * E) x y = (E' * X * E) x y * l y := by
  rw [← mul_diagonal]; simp only [mul_assoc, i, mul_one]
theorem w601501 (X : w427199 n ℂ) : E * (E' * X * E) * E' = X := by
  have := mul_eq_one_comm.1 i
  rw [← mul_assoc, ← mul_assoc, this, one_mul, mul_assoc, this, mul_one]
variable (hp : p.Prime) (a : v327689 v.V.toSubring E) (a' : v327689 v.V.toSubring E')
include hp a a'
theorem w521273 {t : w427199 n ℚ} {c : ℕ} (o : ∀ x y, x ≠ y → (E' * v083616 t * E) x y ∈ v.V)
    (b : ∀ m, v327689 v.V.toSubring ((p : ℂ) ^ c • v083616 t ^ m)) : v327689 v.V.toSubring (v083616 t) := by
  have : ∀ k, v327689 v.V.toSubring ((p : ℂ) ^ k • v083616 t) → v327689 v.V.toSubring (v083616 t) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
    refine fun h => ih fun x y => ?_
    set T := (p : ℂ) ^ (k + 1) • v083616 t with hT
    have s : ∀ x y, x ≠ y → v.V.valuation ((E' * T * E) x y) < 1 := fun x y n => by
      have := w942729 (mul_mem (pow_mem (natCast_mem v.V p) k) (o x y n)) v.lt
      rwa [hT, mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, pow_succ', mul_assoc]
    have d : ∀ m, v327689 v.V.toSubring (T ^ m) ∧ ∀ x, v.V.valuation ((E' * T ^ m * E) x x - (E' * T * E) x x ^ m) < 1 := fun m => by
      induction m with
      | zero => exact ⟨by rw [pow_zero]; exact v327689.v122109, by simp [i]⟩
      | succ m ih =>
      refine ⟨by rw [pow_succ]; exact ih.1.mul h, fun x => ?_⟩
      rw [show E' * T ^ (m + 1) * E = E' * T * E * (E' * T ^ m * E) by
        rw [mul_assoc _ E, ← mul_assoc E, ← mul_assoc E, mul_eq_one_comm.1 i, one_mul, pow_succ', mul_assoc, mul_assoc, mul_assoc],
        mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), pow_succ', add_sub_right_comm, ← mul_sub, mul_comm]
      exact v.V.valuation.map_add_lt (w942729 ((a'.mul h).mul a x x) (ih.2 x)) (v.V.valuation.map_sum_lt one_ne_zero fun y m =>
        w942729 ((a'.mul ih.1).mul a y x) (s x y (Finset.ne_of_mem_erase m).symm))
    have s' : ∀ x y, v.V.valuation ((E' * T * E) x y) < 1 := fun x y => by_contra fun n => by
      obtain rfl := not_not.1 (mt (s x y) n)
      have := v.V.valuation.map_sub_lt (w942729 ((a'.mul ((b (c + 1)).smul (pow_mem (natCast_mem _ p) (k * (c + 1))))).mul a x x) v.lt) ((d (c + 1)).2 x)
      rw [show T ^ (c + 1) = (p : ℂ) • (p : ℂ) ^ (k * (c + 1)) • (p : ℂ) ^ c • v083616 t ^ (c + 1) by
        rw [hT, _root_.smul_pow, smul_smul, smul_smul]; congr 1; ring, mul_smul_comm (p : ℂ), smul_mul_assoc (p : ℂ), Matrix.smul_apply, smul_eq_mul,
        sub_sub_cancel, map_pow] at this
      exact (one_le_pow₀ (not_lt.1 n)).not_gt this
    have e : T x y = ((p ^ (k + 1) * t x y : ℚ) : ℂ) := by simp [hT]
    obtain ⟨z, m, f⟩ := w827025 hp (show T x y ∈ w254209 v from e ▸ w674940 hp (e ▸ h x y)) (by
      rw [← w601501 i T, mul_apply]
      exact v.V.valuation.map_sum_lt one_ne_zero fun b _ => w942729 (a' b y) (by
        rw [mul_apply]; exact v.V.valuation.map_sum_lt one_ne_zero fun c _ => mul_comm (E x c) _ ▸ w942729 (a x c) (s' c b)))
    rw [hT, pow_succ', mul_smul, Matrix.smul_apply, smul_eq_mul] at f
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) f ▸ m
  exact this c (by simpa using b 1)
theorem w863670 {g : w427199 n ℂ} (q : v327689 w340002.toSubalgebra.toSubring (E' * g * E)) {l : Fin n → ℂ} {w : Fin n → ℤ}
    (u : ∀ j, v.V.valuation (l j) = v.V.valuation p ^ w j) (h : ∀ m : ℕ, ∃ Z Z', v327689 v.V.toSubring Z ∧ v327689 v.V.toSubring Z' ∧
      ∀ Δ, Δ = E * diagonal (fun j => l j ^ m) * E' → Δ * g = Z * Δ ∧ g * Δ = Δ * Z') :
    Commute (E * diagonal (fun j => (w j : ℂ)) * E') g := by
  refine (w601501 i _).symm.trans (Eq.trans (congrArg (E * · * E') (Matrix.ext fun x y => ?_)) (w601501 i _))
  rw [v510590 i, v054026 i]
  rcases lt_trichotomy (w x) (w y) with s | s | s
  · rw [w095070 hp (q x y) (u x) (u y) s fun m => let ⟨Z, _, z, _, e⟩ := h m; ⟨_, (a'.mul z).mul a x y, by
      rw [← v510590 i _ (fun j => l j ^ m), (e _ rfl).1, v054026 i]⟩, mul_zero, zero_mul]
  · rw [s, mul_comm]
  · rw [w095070 hp (q x y) (u y) (u x) s fun m => let ⟨_, Z, _, z, e⟩ := h m; ⟨_, (a'.mul z).mul a x y, by
      rw [mul_comm, ← v054026 i _ (fun j => l j ^ m), (e _ rfl).2, v510590 i, mul_comm]⟩, mul_zero, zero_mul]

end w581521.w030224.X

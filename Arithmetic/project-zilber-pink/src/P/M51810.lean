import P.M61678

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w786757
open Matrix w581521.L w581521.w476069 w581521.LT.A w380013 w380013.K w380013.A Complex IsLocalRing Filter
open w692049 (w555103)
open v011509 (v157470 w150603)
open w933418 (v083616 v159054 w940399)
variable {n l p : ℕ}

def w743629 (H : w555103 n l) (ν : Fin n → Fin l → ℤ) (t : Fin n × Fin n × Finset (Fin n) × (Fin n → ℤˣ)) : Fin l → ℤ :=
  (2 : ℤ) • (H.wt t.1 - H.wt t.2.1) - ∑ o ∈ t.2.2.1, ((1 - t.2.2.2 o) * (H.wt t.1 - H.wt t.2.1) ⬝ᵥ ν o) • H.wt o
def w467740 (e : Loc p) (H : w555103 n l) (k : Fin n) (ν : Fin l → ℤ) (u : Fin l → e.Wˣ) : Prop :=
  (∀ v, e.w836620 (v157470 u v) = (v157470 u (v - (v ⬝ᵥ ν) • H.wt k)).1) ∧ (∀ a b, H.wt a ≠ H.wt b → IsUnit ((v157470 u (H.wt a)).1 - v157470 u (H.wt b))) ∧
    IsUnit ((v157470 u (H.wt k)).1 ^ (2 * (p - 1)) - 1)
theorem v709014 (w : w460388) (e : Loc p) {H : w555103 n l} {s op m ν h k ν₁} (r : w929075 H s op m ν h) (hk : k ∈ s) (w412565 : 8 < p)
    (g : ∀ t, w743629 H ν t ≠ 0 → (2 : ResidueField e.W) ^ (w743629 H ν t ⬝ᵥ ν₁) ≠ 1) {u : Fin l → e.Wˣ} {ζ : Fin n → e.Wˣ} {w183258 : e.Wˣ} {ε : Fin n → ℤˣ}
    (u1 : ∀ k, e.w836620 (u k) = u k) (w780697 : ∀ v, residue e.W (v157470 u v) = 2 ^ (v ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (H.wt o ⬝ᵥ ν₁) • ν o)))
    (w991243 : v157470 u (H.wt k) = 1) (z0 : ∀ j : ℤ, ¬ (p + 1 : ℤ) ∣ j → IsUnit ((w183258 ^ j).1 - 1))
    (w617143 : ∀ o ∈ s, o ≠ k → residue e.W (ζ o) = (2 ^ (H.wt o ⬝ᵥ ν₁)) ^ (ε o : ℤ) ∧ e.w836620 (ζ o) = ζ o)
    (w020316 : residue e.W (ζ k) = residue e.W w183258 ^ (ε k : ℤ) ∧ e.w836620 (ζ k) = (ζ k)⁻¹.1) : w467740 e H k (ν k) (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) := by
  classical
  have two : (2 : ResidueField e.W) ≠ 0 := by simpa using w751526 e.v.hp.1 (w231730 w e) two_ne_zero (by simpa using w412565.trans' (by norm_num))
  have c := r.w255345 k (r.w022064 k hk)
  have L : ∀ v, v157470 (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) v = v157470 u v * ∏ o ∈ s, ζ o ^ (v ⬝ᵥ ν o) := fun v => by rw [v011509.w256484, w782656]
  generalize (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u' at *
  have w528174 : v157470 u' (H.wt k) = ζ k ^ (2 : ℤ) := by
    rw [L, w991243, one_mul, Finset.prod_eq_single_of_mem k hk fun o a b => by rw [r.v580090 hk a b.symm, zpow_zero], c.two]
  have zp : ∀ {F : Type} [CommRing F] (φ : e.W →+* F) (a : e.Wˣ) (j : ℤ), φ (a ^ j).1 = (Units.map (φ : e.W →* F) a ^ j).1 := fun φ a j => by
    rw [← map_zpow]; rfl
  have w283547 : ∀ (a : e.Wˣ) (j : ℤ), residue e.W (a ^ j).1 = residue e.W a ^ j := fun a j => (zp _ a j).trans (Units.val_zpow_eq_zpow_val _ _)
  have S1 : ∀ v, e.w836620 (v157470 u' v) = (v157470 u' v * ζ k ^ (2 * -(v ⬝ᵥ ν k))).1 := fun v => by
    rw [L, ← Finset.mul_prod_erase s _ hk, mul_assoc, mul_right_comm, ← _root_.zpow_add]
    simp only [Units.val_mul, map_mul, w184731 u1, Units.coe_prod, map_prod, zp]
    congr 2
    · rw [show Units.map (e.w836620 : e.W →* e.W) (ζ k) = (ζ k)⁻¹ from Units.ext w020316.2, _root_.inv_zpow']; congr 2; ring
    · exact Finset.prod_congr rfl fun o a => by
        rw [show Units.map (e.w836620 : e.W →* e.W) (ζ o) = ζ o from Units.ext (w617143 o (Finset.mem_erase.1 a).2 (Finset.mem_erase.1 a).1).2]
  have nz : ∀ j : ℤ, residue e.W (ζ k ^ j).1 = 1 → (p + 1 : ℤ) ∣ j := fun j a => by_contra fun b =>
    ((z0 _ (mt (ε k).dvd_mul_left.1 b)).map (residue e.W)).ne_zero (by rw [map_sub, map_one, w283547, _root_.zpow_mul, ← w020316.1, ← w283547, a, sub_self])
  refine ⟨fun v => ?_, fun a b ne => (residue_ne_zero_iff_isUnit _).1 fun z => ?_, (residue_ne_zero_iff_isUnit _).1 fun z => ?_⟩
  · rw [S1, _root_.zpow_mul, ← w528174, sub_eq_add_neg, ← neg_smul, v011509.w679042]
    simp only [v157470, ← Finset.prod_zpow, ← _root_.zpow_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · rw [← sub_add_cancel (H.wt a) (H.wt b), v011509.w679042, Units.val_mul, ← sub_one_mul, map_mul, map_sub] at z
    replace z := sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right ((Units.isUnit _).map _).ne_zero)
    have z' := w814979 w e z
    rw [S1, Units.val_mul, map_mul, z, map_one e.w836620, map_one, one_mul] at z'
    have w450000 : (H.wt a - H.wt b) ⬝ᵥ ν k = 0 := by
      have := Int.eq_zero_of_abs_lt_dvd (nz _ z') (by
        have := c.w236842 a; have := c.w236842 b
        rw [sub_dotProduct, abs_lt]; omega)
      omega
    have w846178 : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ), ∏ o ∈ s, (2 : ResidueField e.W) ^ f o = 2 ^ ∑ o ∈ s, f o := fun s f => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s b ih => rw [Finset.prod_insert b, Finset.sum_insert b, zpow_add₀ two, ih]
    refine g (a, b, s, ε) (fun y => ?_) ?_
    · have w253539 : ∀ o ∈ s, (H.wt a - H.wt b) ⬝ᵥ ν o = 0 := fun o t => by
        have := congrArg (· ⬝ᵥ ν o) y
        simp only [w743629, sub_dotProduct _ (∑ _ ∈ _, _), sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at this
        rw [Finset.sum_eq_single_of_mem o t fun o' a b => by rw [r.v580090 a t b, mul_zero], (r.w255345 o (r.w022064 o t)).two] at this
        exact (mul_eq_zero.1 (show (ε o : ℤ) * _ = 0 by linarith)).resolve_left (ε o).ne_zero
      rw [w743629, Finset.sum_eq_zero fun o t => by rw [w253539 o t, mul_zero, zero_smul], sub_zero] at y
      exact ne (sub_eq_zero.1 ((smul_eq_zero.1 y).resolve_left two_ne_zero))
    · rw [L, Units.val_mul, map_mul, w780697, Units.coe_prod, map_prod, Finset.prod_congr rfl (g := fun o =>
        2 ^ (H.wt o ⬝ᵥ ν₁ * ε o * (H.wt a - H.wt b) ⬝ᵥ ν o)) fun o t => (em (o = k)).elim (fun q => by rw [q, w450000]; simp) fun q => by
          rw [w283547, (w617143 o t q).1, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_assoc], w846178, ← zpow_add₀ two, map_one] at z
      rw [← z]
      simp only [w743629, sub_dotProduct _ (∑ _ ∈ _, _), sum_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_sub, dotProduct_sum, dotProduct_smul,
        sub_add, ← Finset.sum_sub_distrib]
      congr 2
      exact Finset.sum_congr rfl fun o _ => by ring
  · rw [w528174, map_sub, map_one, sub_eq_zero, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← _root_.zpow_mul] at z
    have := Int.le_of_dvd (by omega) (dvd_sub (dvd_mul_left (p + 1 : ℤ) 4) (nz _ z))
    omega

variable {D : w063846} {𝒞 : D.v410370} [Fact p.Prime] {e : w579524 D 𝒞 p}
theorem w983316 {n l} (H : w555103 n l) (u : Fin l → e.Wˣ) : w364621 e (w150603 H u) = w150603 H fun k => Units.map (w665339 e.toLoc : e.W →* ℂ) (u k) := w532284 H (w665339 e.toLoc) u
variable (e) in
def w536022 : Prop := ∀ ν (z : e.Wˣ) (k : ℕ), e.w836620 z = z → ∃ (θ : w427199 D.n ℚ) (u : Fin e.l₀ → e.Wˣ), v747052 D p θ ∧
  v159054 θ D.y₀ = D.y₀ ∧ v083616 θ * e.P₀ = e.P₀ * w364621 e (w150603 e.H₀ u) ∧ (∀ k, e.w836620 (u k) = u k) ∧ ∀ w, (p : e.W) ^ k ∣ (v157470 u w).1 - (z ^ (w ⬝ᵥ ν)).1 ∧
    ((∀ (σ : w509195) V, w847231 e.H₀ e.H₀ (e.P₀⁻¹ * e.P₀.map σ) V → (w ᵥ* V) ⬝ᵥ ν = 0) → v157470 u w = 1)
variable {s op m ν h k T} (t : v568754 e) (r : w929075 e.H₀ s op m ν h) (w557745 : ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, w287700 e.P₀ σ a k) (w076561 : k ∈ s)
  (hT : v015092 T = Submodule.span ℂ {v | ∃ o ∈ s, v = e.P₀ *ᵥ h o ∨ v = e.P₀ *ᵥ w779527 o ∨ v = e.P₀ *ᵥ w779527 (op o)})
include t r w557745 w076561
theorem v568754.v918387 (w788783 : w586316) (w412565 : 8 < p) (hm : ∀ o ∈ s, (m o).natAbs < p) (τ : Fin D.n → e.Wˣ) (η : Fin D.n → ℤˣ)
    (ht : ∀ o ∈ s, e.w836620 (τ o) = (τ o ^ (η o : ℤ)).1 ∧ residue e.W (τ o) ^ 4 ≠ 1)
    (ap : ∀ (J : Set (Fin D.n)) (x : w295602 D.n e.W) (k : ℕ),
      (∀ (σ : w509195) i j, (e.P₀⁻¹ * e.P₀.map σ) i j ≠ 0 → (i ∈ J ↔ j ∈ J)) → (∀ i, e.w836620 (x i) = x i ∧ (i ∉ J → x i = 0)) →
      ∃ (a : w295602 D.n ℚ) (x' : w295602 D.n e.W), v337716 (w729349 a) = (e.P₀ *ᵥ fun i => (e.ι (x' i) : ℂ)) ∧
        ∀ i, e.w836620 (x' i) = x' i ∧ (i ∉ J → x' i = 0) ∧ (p : e.W) ^ k ∣ x' i - x i) :
    ∃ y ∈ D.X, ∃ g ∈ U e.H₀ e.w.V.toSubring {v | ∃ a σ, w287700 e.P₀ σ a k ∧ e.H₀.wt a = v}, ∃ (ζ : Fin D.n → e.Wˣ) (ε : Fin D.n → ℤˣ),
      v337716 y = e.P₀ *ᵥ g *ᵥ e.P₀⁻¹ *ᵥ v337716 D.y₀ ∧
      v337716 y - v337716 D.y₀ ∈ Submodule.span ℂ {v | ∃ o ∈ s, v = e.P₀ *ᵥ h o ∨ v = e.P₀ *ᵥ w779527 o ∨ v = e.P₀ *ᵥ w779527 (op o)} ∧
      (∀ o ∈ s, residue e.W (ζ o) = residue e.W (τ o) ^ (ε o : ℤ) ∧ e.w836620 (ζ o) = (ζ o ^ (η o : ℤ)).1) ∧ ∀ σ : w509195, ∀ o ∈ s, ∃ o' ∈ s, ∃ ε : ℤˣ,
        S σ ((e.P₀ * g) *ᵥ h o) = ((ε : ℤ) : ℂ) • (e.P₀ * g) *ᵥ h o' ∧ σ (w665339 e.toLoc (ζ o)) = w665339 e.toLoc (ζ o') ^ (ε : ℤ) := by
  classical
  have d := t.d
  have f := r.w022064 k w076561
  have w542239 : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → ∃ b : e.W, z * b = 1 ∧ e.w836620 b = b := fun z a b => by
    have u := (residue_ne_zero_iff_isUnit (z : e.W)).1 (map_intCast (residue e.W) z ▸ w751526 e.v.hp.1 (w231730 t.w e.toLoc) a b)
    exact u.exists_right_inv.imp fun c q => ⟨q, u.mul_left_cancel (by rw [q, ← map_intCast e.w836620, ← map_mul, q, map_one])⟩
  obtain ⟨hf, f1, f2⟩ := w542239 2 two_ne_zero (by omega)
  choose! m768693 m1 w066881 using fun o u => w542239 (m o) (r.w255345 o (r.w022064 o u)).ne (hm o u)
  choose! w396367 d1 d2 using fun o u => w373856 t.w e.toLoc w788783 (by omega) (τ o) (η o) (ht o u).1 (ht o u).2
  have w215611 : ∀ o, e.H₀.wt o ≠ 0 → op (op o) = o := fun o u =>
    (e.H₀.one _ _ (by rw [(r.w255345 _ (r.w255345 o u).v314753).v480196, (r.w255345 o u).v480196, neg_neg]) u).symm
  have on : ∀ o ∈ s, op o ∉ s := fun o u v => by
    have c := r.w255345 o (r.w022064 o u)
    have c1 := c.w367541
    have c2 := c.two
    have := r.v580090 v u fun q => by rw [q] at c1; omega
    omega
  obtain ⟨a₁, y, w223984, y2⟩ := ap {a | ∃ σ, w287700 e.P₀ σ a k} (fun a => if a ∈ s then 1 else if op a ∈ s ∧ e.H₀.wt a ≠ 0 then 2 * w396367 (op a) * m768693 (op a) else 0) 1
    (fun σ i j q => ⟨fun ⟨_, u⟩ => ⟨_, d.w894178 (d.w349797 q ((d.sj σ).w369883 q ((d.sj _).w312908 u f))) u f⟩, fun ⟨_, u⟩ => ⟨_, d.w894178 q u f⟩⟩) fun i =>
      ⟨by split_ifs with a b; exacts [map_one _, by rw [map_mul, map_mul, d1 _ b.1, w066881 _ b.1, map_ofNat], map_zero _], fun q => by
        rw [if_neg fun a => q ((w557745 i).1 ⟨i, a, .inl rfl⟩), if_neg fun a => q ((w557745 i).1 ⟨_, a.1, .inr (w215611 i a.2).symm⟩)]⟩
  have w425014 : w833697 e.P₀ fun i => w665339 e.toLoc (y i) := by have := d.w011259 a₁; rwa [w223984, d.v836415] at this
  obtain ⟨a₀, m₀, n₀⟩ := d.w588738
  have w962180 := d.w305471 r m₀ (fun o u => n₀ o (r.w022064 o u)) w425014
  have c₀ := d.w032096 (M.w318149 (w663332 m₀))
  have r₀ := d.w011259 a₀
  choose! w219224 w916375 w456038 w475049 using fun o u => v236714 t.w e.toLoc (c := v599770 e.H₀ o (e.P₀⁻¹ *ᵥ v337716 (w729349 a₀))) (by
    rw [w951696, ad, Matrix.sum_apply]
    exact sum_mem fun i _ => mul_mem (w873338 (t.w536605 (A := e.K) fun w => w.1.2).2 (fun j => LT.w962482 a₀ ▸ SubfieldClass.ratCast_mem e.K (a₀ j)) i)
      (intCast_mem _ _)) (n₀ o (r.w022064 o u)) (d.w233545 r₀ c₀ (d.w094304 t.v458770.1))
  generalize e.P₀⁻¹ *ᵥ v337716 (w729349 a₀) = x₀ at *
  obtain ⟨N, ⟨y₁, w362432, z, w617143, w020316⟩, hN⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt))).eventually w962180).and
      (eventually_all.2 fun o => eventually_gt_atTop (w219224 o).toNat)).exists
  have w153357 : (p : ℂ) ^ N ≠ 0 := pow_ne_zero _ (v918797 e.toLoc)
  push_cast at w617143 w020316
  have hx : ∀ o ∈ s, w665339 e.toLoc (p * (w916375 o * p ^ (N - w219224 o - 1).toNat)) = p ^ N * v599770 e.H₀ o x₀ := fun o u => by
    have := hN o
    rw [w475049 o u, map_mul, map_mul, map_pow, map_natCast, mul_left_comm, mul_left_comm (_ ^ N), ← pow_succ', ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ (v918797 e.toLoc)]
    congr 2; omega
  have w207706 : w665339 e.toLoc hf = 2⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [map_ofNat] using congrArg (w665339 e.toLoc) f1)
  have w209388 : ∀ o ∈ s, (p ^ N * z o) ^ 2 = (p ^ N * v599770 e.H₀ o x₀) ^ 2 + m o / 2 * w665339 e.toLoc (y o) * w665339 e.toLoc (y (op o)) := fun o u => by
    rw [mul_pow, w617143 o u, inv_pow]; field_simp
  choose! Z ζ ε e1 e2 w694113 using fun o u => d2 o u ((p * (w916375 o * p ^ (N - w219224 o - 1).toNat)) ^ 2 + m o * hf * y o * y (op o)) (p ^ N * z o)
    (by simp only [map_add, map_mul, map_pow, map_natCast, map_intCast, w456038 o u, f2, (y2 _).1]) (by
      have w087246 := (w045275 t.w e.toLoc).2 (pow_one (p : e.W) ▸ (y2 o).2.2)
      have w105579 := (w045275 t.w e.toLoc).2 (pow_one (p : e.W) ▸ (y2 (op o)).2.2)
      rw [if_pos u] at w087246
      rw [if_neg (on o u), w215611 o (r.w022064 o u), if_pos ⟨u, (r.w255345 o (r.w022064 o u)).v314753⟩] at w105579
      rw [map_add, map_pow, map_mul, map_natCast, w231730 t.w, zero_mul, zero_pow two_ne_zero, zero_add, map_mul, map_mul, w087246, w105579, ← map_mul, ← map_mul]
      exact congrArg _ (by push_cast at f1; linear_combination (m o * m768693 o * w396367 o) * f1 + w396367 o * m1 o u))
    (by rw [w209388 o u, map_add, map_pow, hx o u, map_mul, map_mul, map_mul, w207706, map_intCast, div_eq_mul_inv])
  have z0 : ∀ o ∈ s, (p : ℂ) ^ N * z o ≠ 0 := fun o u => e1 o u ▸ ((Z o).isUnit.map _).ne_zero
  obtain ⟨g, g1, g2⟩ := r.w645499 (A := e.w.V.toSubring) (Ψ := {v | ∃ a σ, w287700 e.P₀ σ a k ∧ e.H₀.wt a = v}) (fun o => p ^ N * v599770 e.H₀ o x₀)
    (fun i => w665339 e.toLoc (y i)) (fun o => p ^ N * z o) fun o u => by
      obtain ⟨b, hb⟩ := (residue_ne_zero_iff_isUnit (Z o + p * (w916375 o * p ^ (N - w219224 o - 1).toNat) : e.W)).1 (by
        simp [w231730 t.w, ((Z o).isUnit.map (residue e.W)).ne_zero])
      have q := congrArg (w665339 e.toLoc) hb
      rw [map_add, hx o u, e1 o u] at q
      refine ⟨⟨_, ((w557745 _).1 ⟨o, u, .inl rfl⟩).imp fun _ a => ⟨a, rfl⟩⟩, ⟨_, ((w557745 _).1 ⟨o, u, .inr rfl⟩).imp fun _ a => ⟨a, rfl⟩⟩, z0 o u,
        q ▸ (b.isUnit.map _).ne_zero, w209388 o u, ?_, ?_⟩
      · simpa [← e1 o u, w207706, div_eq_mul_inv] using w309189 e.toLoc (-y o * ((Z o)⁻¹.1 * hf))
      · simpa [← q, div_eq_mul_inv] using w309189 e.toLoc (y (op o) * b⁻¹.1)
  refine ⟨y₁, w362432, g, g1, ζ, ε, ?_, ?_, w694113, fun σ o u => ?_⟩
  · rw [w020316, g2 _ (d.w032096 (M.w318149 e.w641148.1.2.2))]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun o u => ?_))
    have := right_ne_zero_of_mul (z0 o u)
    rw [inv_pow]
    match_scalars <;> field_simp
  · simp only [w020316, mulVec_add, d.w830936, add_sub_cancel_left, mulVec_sum, mulVec_smul, mulVec_sub]
    exact sum_mem fun o u => Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (add_mem (add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inl rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inr (.inl rfl)⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inr (.inr rfl)⟩)))) (Submodule.subset_span ⟨o, u, .inl rfl⟩))
  have w552813 : ∀ o ∈ s, (e.P₀ * g) *ᵥ h o = (p ^ N * z o)⁻¹ • ((p : ℂ) ^ N • e.P₀ *ᵥ (v599770 e.H₀ o x₀ • h o) +
      e.P₀ *ᵥ (w665339 e.toLoc (y o) • w779527 o + w665339 e.toLoc (y (op o)) • w779527 (op o))) := fun o u => by
    rw [← mulVec_mulVec, g2 _ (r.co o).1, Finset.sum_eq_single_of_mem o u fun o' a b => by rw [(r.co o).2, r.v580090 a u b]; simp, (r.co o).2,
      (r.w255345 o (r.w022064 o u)).two, ← mulVec_smul, ← mulVec_add, ← mulVec_smul]
    exact congrArg _ (by module)
  obtain ⟨o₁, q⟩ := d.w402764 σ o
  obtain ⟨_, q'⟩ := (w557745 o).1 ⟨o, u, .inl rfl⟩
  obtain ⟨o', u', w105579⟩ := (w557745 o₁).2 ⟨_, d.w894178 q q' f⟩
  obtain ⟨t1, t2, w823203, w748634⟩ := d.w841834 r r₀ c₀ w425014 u u' (w105579.imp (· ▸ q) (· ▸ q))
  refine ⟨o', u', ?_⟩
  rw [w552813 o u, w552813 o' u', e2 o u, e2 o' u', w768669, map_add, w768669, t1, t2, map_inv₀, map_div₀, map_add, map_sub, map_one, map_pow, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show σ (p ^ N * z o) ^ 2 = (p ^ N * z o') ^ 2 by
    rw [← map_pow, w209388 o u, w209388 o' u', map_add, w748634, map_pow, map_mul, mul_pow, w823203, map_pow, map_natCast, mul_pow]) with q | q
  · exact ⟨1, by simp [q]⟩
  · exact ⟨-1, by simp [q, inv_neg, sub_eq_add_neg]⟩
include hT
theorem v568754.w456816 (w962180 : w536022 e) {w366876} (z : ∀ a σ, w287700 e.P₀ σ a k → e.H₀.wt a ⬝ᵥ w366876 = 0) {b : e.Wˣ} (c : e.w836620 b = b) : ∃ (θ : w427199 D.n ℚ) (u : Fin e.l₀ → e.Wˣ),
    v747052 D p θ ∧ v083616 θ * e.P₀ = e.P₀ * w364621 e (w150603 e.H₀ u) ∧ (∀ k, e.w836620 (u k) = u k) ∧ (∀ w, (p : e.W) ∣ (v157470 u w).1 - (b ^ (w ⬝ᵥ w366876)).1) ∧
      v157470 u (e.H₀.wt k) = 1 ∧ (∀ g ∈ U e.H₀ e.w.V.toSubring {v | ∃ a σ, w287700 e.P₀ σ a k ∧ e.H₀.wt a = v}, Commute (w364621 e (w150603 e.H₀ u)) g) ∧
      (∀ x ∈ D.v460018 T D.y₀, w933418.v159054 θ x = x) ∧ ∀ α, w933418.w788159 D e.r 3 T α → Commute α θ := by
  obtain ⟨θ, u, a1, -, a2, a3, w560602⟩ := w962180 w366876 b 1 c
  obtain ⟨w747348, w583709, w462446, w810668⟩ := t.d.w456816 r w557745 (r.w022064 k w076561) hT (a2.trans (congrArg _ (w983316 _ _))) z fun w q =>
    Units.ext ((w224853 _ _ _).symm.trans (by rw [(w560602 w).2 q]; exact map_one _))
  exact ⟨θ, u, a1, a2, a3, fun w => pow_one (p : e.W) ▸ (w560602 w).1, Units.ext (w316243 e.toLoc ((w224853 _ _ _).trans (by rw [w747348]; simp))),
    fun g q => w983316 e.H₀ u ▸ w583709 g (w185369 (fun i a b _ _ => w676317 a b (Subring.mem_top _)) q), w462446, w810668 _ _⟩
omit t r w557745 w076561 hT
theorem w080993 (w : w460388) (w788783 : w586316) (ap : w394847) (w794211 : w187849) (w962180 : w876214) (w302158 : w243879) (rk : w730203) : w794137 := fun D C g w996693 => by
  classical
  have d := w551679 D C g
  choose! op m ν hc using fun o (f : g.H₀.wt o ≠ 0) => d.σ.w672810 f
  choose h hh using fun o => v819051 d.σ (ν o)
  obtain ⟨c₁, h₁⟩ := w145165 w788783 (fun (J : Finset _) π => w688233 g.H.L π ∧ ∀ i, g.H.wt i ≠ 0 → π *ᵥ w779527 i = if i ∈ J then w779527 i else 0)
    (fun J π π' a b => sub_eq_zero.1 (w688233.v852754 g.hH.1 (fun y => (a.1 y).sub_left (b.1 y)) fun i f => by rw [sub_mulVec, a.2 i f, b.2 i f, sub_self]))
    fun J π σ a => ⟨a.1.map σ, fun i f => by
      have : S σ (w779527 i) = w779527 i := funext fun j => show σ (w779527 i j) = _ by by_cases e : j = i <;> simp [e]
      rw [← this, ← w768181, a.2 i f, apply_ite (S σ), map_zero]⟩
  obtain ⟨c₂, -, h₂⟩ := ap D C g w996693
  obtain ⟨c₃, -, h₃⟩ := w962180 D C g w996693
  obtain ⟨ν₁, c₄, h₄⟩ := w917188 (w743629 g.H₀ ν)
  obtain ⟨w319233, -, h₅, -⟩ := d.σ.w507285
  refine ⟨c₁ + c₂ + c₃ + c₄ + w319233 + 8, by omega, fun p _ e u l F w368920 i f w357546 => ?_⟩
  obtain ⟨a1, a2⟩ := h₂ p e u (by omega)
  have nm : w536022 e := h₃ p e u (by omega)
  subst u
  have t : v568754 e := ⟨w, d, a1⟩
  replace d := t.d
  replace h₄ := fun a b => h₄ a b _ p e.v.hp.1 (by omega) (w231730 w e.toLoc)
  have fr := (w826993 (s := e.tow681938)).1 w368920.fr.1
  have q := d.w927492 fr w368920.fr.2.2
  obtain ⟨V, w454046⟩ := q.w454046
  obtain ⟨k, a₀⟩ := q.row i
  have f₀ := q.w369883 a₀ f
  obtain ⟨s, r, w076561, w557745⟩ := d.w059429 (fun o f => (w302158 D _ _ _ _ w996693 d o f).2) ⟨d.σ, hc, hh, by simp, by simp⟩ f₀
  obtain ⟨⟨σ₁, w597550⟩, W, w247127, w187560, w850106⟩ := w302158 D _ _ _ _ w996693 d k f₀
  obtain ⟨k₁, r₁⟩ := d.w402764 σ₁ k
  have f₁ := (d.sj σ₁).w312908 r₁ f₀
  obtain ⟨T, w928543, hT⟩ := rk D _ _ _ _ s op m ν h k₁ d r f₁ (fun z => w597550 (by rw [d.w801719 r₁ f₀, map_smul, z, smul_zero])) fun a =>
    (w557745 a).trans ⟨fun ⟨_, u⟩ => ⟨_, d.w894178 u (d.w349797 r₁ f₀) f₁⟩, fun ⟨_, u⟩ => ⟨_, d.w894178 u r₁ f₀⟩⟩
  obtain ⟨π, cd, w553975, w358770, w716309⟩ := w314679 (w451517 e.hH.1) (W := W.map (w364621 e F).mulVecLin) (by
    rintro x _ ⟨y, u, rfl⟩
    obtain ⟨x, rfl⟩ := fr.w020667 x
    exact ⟨_, w247127 x y u, fr.lm x y⟩)
  obtain ⟨π, rfl⟩ := h₁ p e.toLoc (by omega) (Finset.univ.filter fun j => π *ᵥ w779527 j = w779527 j) π ⟨cd, fun j u => by
    split_ifs with a
    · exact (Finset.mem_filter.1 a).2
    have b := w358770 _ (w553975 (w779527 j))
    conv_lhs at b => rw [cd.v345744 e.hH.1 u, mulVec_smul]
    exact by_contra fun z => a (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [cd.v345744 e.hH.1 u, smul_left_injective ℂ z (b.trans (one_smul _ _).symm), one_smul]⟩)⟩
  have w855738 : ∀ j a, w665339 e.toLoc ((π *ᵥ Pi.single j 1) a) = (π.map (w665339 e.toLoc) *ᵥ w779527 j) a := fun j a => by simp
  have w249014 : w609625 e.H π i := ⟨w663732 ((w014189 _ _).trans (ext_iff_mulVec.2 fun x => (mulVec_mulVec _ _ _).symm.trans (w358770 _ (w553975 x)))),
    fun y => w663732 (by
      rw [w014189, w014189, show w364621 e (ad e.H.L e.W y) = ad e.H.L ℂ (w665339 e.toLoc ∘ y) from Matrix.ext fun a b =>
        show w665339 e.toLoc _ = _ by simp [ad, Matrix.sum_apply]]
      exact (cd _).eq), funext fun a => w316243 e.toLoc (by
        rw [w855738, w358770 _ ((Submodule.smul_mem_iff _ a₀).1 ⟨_, w187560, (mulVec_mulVec _ _ _).trans (q.v345744 a₀ f)⟩)]
        by_cases b : a = i <;> simp [b])⟩
  obtain ⟨w183258, w617143, w020316⟩ := (w788783.2 p e.toLoc (by omega)).2.2
  obtain ⟨two, w731930⟩ := (residue_ne_zero_iff_isUnit (2 : e.W)).1 (by
    simpa [map_ofNat] using w751526 e.v.hp.1 (w231730 w e.toLoc) two_ne_zero (by omega))
  have w283547 : ∀ (j : ℤ), residue e.W (two ^ j).1 = 2 ^ j ∧ e.w836620 (two ^ j).1 = (two ^ j).1 := fun j =>
    ⟨by rw [← map_ofNat (residue e.W) 2, ← w731930]; exact (congrArg Units.val (map_zpow (Units.map (residue e.W : e.W →* ResidueField e.W)) two j)).trans
          (Units.val_zpow_eq_zpow_val _ _),
      congrArg Units.val ((map_zpow (Units.map (e.w836620 : e.W →* e.W)) two j).trans (congrArg (· ^ j) (Units.ext (by simp [w731930, map_ofNat]))))⟩
  obtain ⟨y, w362432, g, g1, ζ, ε, w223984, y2, e1, e2⟩ := t.v918387 r w557745 w076561 w788783 (by omega) (fun o u => (h₅ (r.w255345 o (r.w022064 o u))).trans_lt (by omega))
    (fun o => if o = k then w183258 else two ^ (e.H₀.wt o ⬝ᵥ ν₁)) (fun o => if o = k then -1 else 1) (fun o u => by
      split_ifs
      · exact ⟨by simpa using w617143, fun z => ((w020316 4 fun a => by have := Int.le_of_dvd four_pos a; omega).map (residue e.W)).ne_zero (by
          simp [zpow_ofNat, z])⟩
      have : w743629 e.H₀ ν (o, op o, ∅, 1) = (4 : ℤ) • e.H₀.wt o := by rw [w743629, (r.w255345 o (r.w022064 o u)).v480196, Finset.sum_empty]; module
      exact ⟨by simpa using (w283547 _).2, fun z => h₄ _ (this ▸ smul_ne_zero four_ne_zero (r.w022064 o u)) (by
        rw [← z, (w283547 _).1, ← zpow_natCast, ← _root_.zpow_mul, mul_comm]; exact congrArg _ (this ▸ smul_dotProduct _ _ _))⟩) a2
  obtain ⟨θ₁, u₁, -, w747348, w583709, w462446, w810668, w623347, -⟩ := t.w456816 r w557745 w076561 hT nm (w366876 := (2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) (fun a σ u => by
    obtain ⟨o, v, b⟩ := (w557745 a).2 ⟨σ, u⟩
    have : e.H₀.wt o ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) = 0 := by
      rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single_of_mem o v fun o' a b => by rw [dotProduct_smul, r.v580090 v a b.symm, smul_zero],
        dotProduct_smul, dotProduct_smul, (r.w255345 o (r.w022064 o v)).two, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    rcases b with rfl | rfl
    exacts [this, by rw [(r.w255345 o (r.w022064 o v)).v480196, neg_dotProduct, this, neg_zero]]) (b := two) (by simp [w731930, map_ofNat])
  obtain ⟨s1, s2, w624511⟩ := v709014 w e.toLoc r w076561 (by omega) h₄ (ε := ε) (ζ := ζ) w583709 (fun v => ((w045275 w e.toLoc).2 (w462446 v)).trans (w283547 _).1) w810668 w020316
    (fun o u b => by simpa [b, (w283547 _).1] using e1 o u) (by simpa using e1 k w076561)
  have γ := (w507285 d.σ).1
  obtain ⟨g', g2, gg⟩ := v011509.w340419 γ.tow161820 g1
  have le : U e.H₀ e.w.V.toSubring {v | ∃ a σ, w287700 e.P₀ σ a k ∧ e.H₀.wt a = v} ≤ G e.H₀ ⊤ e.w.V.toSubring :=
    w185369 fun i a _ _ c => w808477 a (AddSubgroup.mem_top _) c
  have lm := d.v858588.mul (w842970.2 (γ.w667625 (le g1)).2)
  have pp : e.P₀ * g * (g' * e.P₀⁻¹) = 1 := v011509.w962140 d.r gg
  have w296076 := mul_eq_one_comm.1 pp
  have w425014 := fun σ => v343061 r lm pp (fun o => Units.map (w665339 e.toLoc : e.W →* ℂ) (ζ o)) fun o u => by simpa using e2 σ o u
  rw [show diagonal _ = w364621 e (w150603 e.H₀ fun j => ∏ o ∈ s, ζ o ^ ν o j) by
    rw [w983316, w150603]; simp only [map_prod, map_zpow, w782656]] at w425014
  have ra' : ∀ σ : w509195, (e.P₀ * g * w364621 e (w150603 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹)).map σ =
      e.P₀ * g * w364621 e (w150603 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹) := fun σ => by
    rw [← v011509.w119666, w014189, ← mul_assoc (_ * g), mul_assoc _ g, ← (w623347 g g1).eq, ← mul_assoc e.P₀, ← w747348, mul_assoc (v083616 θ₁), mul_assoc (v083616 θ₁),
      mul_assoc (v083616 θ₁), Matrix.map_mul, w425014, show (v083616 θ₁).map σ = v083616 θ₁ from Matrix.ext fun i j => map_ratCast σ (θ₁ i j)]
  generalize (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u at *
  have c := t.w536605 (A := e.w.V.toSubring) (w309189 e.toLoc)
  have w399631 : IsUnit (2 : e.w.V.toSubring) := map_ofNat e.ι 2 ▸ (w731930 ▸ two.isUnit).map e.ι
  have en : ∀ u i j, (e.P₀ * g * w364621 e (w150603 e.H₀ u) * (g' * e.P₀⁻¹)) i j ∈ e.w.V.toSubring := fun u =>
    w138027 (w138027 (w138027 c.1 (w740360 w399631 (le g1))) fun _ _ => w309189 e.toLoc _) (w138027 (w740360 w399631 (le g2)) c.2)
  obtain ⟨θ', t1, t2, w823203⟩ := w794211 D p e.w _ _ y w362432 e.v.hp.1 (w842970.1 ((lm.mul (w842970.2 (w983316 e.H₀ u ▸ v011509.w713257 _))).mul (lm.v308409 pp))) (by
    rw [mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), w296076, one_mul, ← mul_assoc (w364621 e _), ← w014189, v011509.w798973,
      show w364621 e (1 : w427199 D.n e.W) = 1 from map_one (w665339 e.toLoc).mapMatrix, one_mul, pp]) ra' (by
    rw [w223984, mulVec_mulVec _ e.P₀, ← mulVec_mulVec _ _ (g' * _), mulVec_mulVec _ (g' * _), w296076, one_mulVec, ← mulVec_mulVec, w983316,
      w661288 (d.w032096 (M.w318149 e.w641148.1.2.2))]) fun i j => ⟨en u i j, en u⁻¹ i j⟩
  obtain ⟨g₀, w731638, w969539⟩ := q.w008801 (w185369 (fun i a b _ _ => w676317 a b (Subring.mem_top _)) g2)
  have w120277 : g₀ * w364621 e F = w364621 e F * (e.P₀ * (g' * e.P₀⁻¹)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, w969539, Matrix.mul_assoc, Matrix.mul_assoc, d.r, Matrix.mul_one]
  have w514042 : ∀ u, w364621 e F * e.P₀ * w364621 e (w150603 e.H₀ u) = w364621 e (w150603 e.H fun k => v157470 u (V k)) * (w364621 e F * e.P₀) := fun u => by
    rw [w983316, w983316, w454046.w150603]
    exact congrArg (w150603 e.H · * _) (funext fun k => Units.ext (w224853 _ _ _).symm)
  obtain ⟨i', m', ν', ci⟩ := e.hH.1.w672810 f
  clear h₁ h₂ h₃ h₄ a1 a2 e1 e2 w425014 ra' en c w747348 w583709 w462446 w810668 w623347 w283547 hc hh
  refine ⟨T, θ', fun j => (v157470 u (e.H.wt j ᵥ* V)).1, π, y, ⟨w362432, w990276.2 fun φ => ?_⟩, g₀, w731638, w928543, w249014, ⟨t2, w823203, w826993.2 (fr.w391106 ((w507285 e.hH.1).1.w667625 w731638)
    (w842970.1 (lm.mul (d.v858588.v308409 d.r))) (by rw [mul_assoc, ← mul_assoc _ e.P₀, d.w384715, one_mul, pp]) (by simp only [w223984, ← mulVec_mulVec]) w120277), ?_,
      fun a b ne => ?_, fun a z => by simp [z, v011509.w378349], fun a => ?_⟩, ⟨i, w249014, by simpa only [← w454046 i k a₀] using w624511⟩, fun ν₂ b w595371 w582664 => ?_⟩
  · convert w101330.1 (hT ▸ y2) (φ.comp (reLm.restrictScalars ℚ)) using 1
    exact funext fun j => by simp [v337716]
  · rw [w120277, t1, Matrix.mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), w296076, one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w514042]
    simp only [w150603, w886156, Matrix.mul_assoc]
  · obtain ⟨a', x1⟩ := q.row a
    obtain ⟨b', w838305⟩ := q.row b
    simpa only [← w454046 _ _ x1, ← w454046 _ _ w838305] using s2 a' b' fun z => ne (q.w303202 x1 w838305 z)
  · obtain ⟨b, x1⟩ := e.hH.1.w848984 ci ⟨a, rfl⟩
    refine ⟨b, ?_, Fin.ext (Int.natCast_inj.1 ?_)⟩
    · beta_reduce
      rw [s1, x1, w224420, sub_vecMul, smul_vecMul, ← w454046 i k a₀, ← dotProduct_mulVec, q.w511153 w454046 a₀ ci (r.w255345 k f₀)]
    · rw [← e.hH.2.2, ← e.hH.2.2, x1, w851902, w357546, mul_zero, sub_zero]
  obtain ⟨w366876, rfl, x1, -⟩ := q.lift w454046 ν₂
  obtain ⟨θ, v, v1, v2, v3, w490815, -, w269817, v6, w623771⟩ := t.w456816 r w557745 w076561 hT nm (w366876 := w366876) (fun a σ u => by
    have x0 := (w454046.v580090 a₀ w366876).trans w595371.1
    rcases w850106 σ with ⟨o, z, w838305, w862646⟩ | w838305
    · obtain rfl := d.w344792 u (d.w535553 w862646) f₀
      exact w838305.elim (fun w838305 => w838305 ▸ x0) fun w838305 => by rw [v011509.w964868 w838305, x0, neg_zero]
    by_cases! o : ∃ j, (w364621 e F * e.P₀) j a ≠ 0
    · obtain ⟨j, o⟩ := o
      refine (w454046.v580090 o w366876).trans (w595371.2 j (funext fun b => w316243 e.toLoc ((w855738 j b).trans ((congrFun (w716309 _ ?_) b).trans (map_zero _).symm))))
      rintro _ ⟨z, w862646, rfl⟩
      have := fr.lm (S σ (e.P₀ *ᵥ w779527 k)) z
      rw [w838305 z w862646, mulVec_zero, d.w801719 u f₀, mulVec_smul, mulVec_mulVec, q.v345744 o (q.w312908 o ((d.sj σ).w312908 u f₀)), smul_smul, map_smul,
        LinearMap.smul_apply] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (mul_ne_zero u o)
    · exact x1 a (funext fun j => by simpa using o j)) w582664
  refine ⟨θ, _, w317680 (u := fun k => v157470 v (V k)) fun k => w184731 v3 _, v1, ?_, fun a a' => ?_, w865829 ?_, v6, w623771⟩
  · rw [← Matrix.mul_one (_ * v083616 θ), ← d.r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (v083616 θ), v2, ← Matrix.mul_assoc, w514042, w014189, Matrix.mul_assoc,
      Matrix.mul_assoc, d.r, Matrix.mul_one]
  · rw [w150603, w555103.w857491, diagonal_sub, diagonal_apply, pow_one, Ideal.mem_span_singleton]
    split_ifs
    exacts [by rw [w886156, dotProduct_mulVec]; exact w490815 _, dvd_zero _]
  · have w838305 : v083616 θ = e.P₀ * w364621 e (w150603 e.H₀ v) * e.P₀⁻¹ := by rw [← v2, mul_assoc, d.r, mul_one]
    have w862646 : Commute (w364621 e (w150603 e.H₀ v)) (w364621 e (w150603 e.H₀ u)) := by
      change _ * _ = _ * _
      rw [← w014189, ← w014189, v011509.w119666, v011509.w119666, mul_comm]
    have w023185 := (((w269817 g g1).mul_right w862646).mul_right (w269817 g' g2)).eq
    rw [w728465, w728465, t1, w838305]
    linear_combination (norm := noncomm_ring) e.P₀ * w023185 * e.P₀⁻¹            + e.P₀ * w364621 e (w150603 e.H₀ v) * d.w384715 * g * w364621 e (w150603 e.H₀ u) * g' * e.P₀⁻¹ -
      e.P₀ * g * w364621 e (w150603 e.H₀ u) * g' * d.w384715 * w364621 e (w150603 e.H₀ v) * e.P₀⁻¹

end w581521.w556393.w786757

import P.M33056
import P.M77000
import P.M63997
import P.M08529

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w209888.w648785
open Matrix w581521.E w581521.E.w590302 w581521.Z.v080436 w581521.L IsUltrametricDist w695490 w179553 w581521.w240050.K
open W (w039537 v699051)
open w810138.F (w966260 v575289 v952115 w738794 v556251 w989219 dim)
variable {l : ℕ} [Fact l.Prime] {D : w063846} {M a b B : ℕ} {ε : w427199 D.n ℚ_[l]} {n : ℕ} {A u v : w427199 n ℚ_[l]} {s t : ℚ_[l]}

def ex (A : w427199 n ℚ_[l]) (s : ℚ_[l]) : w427199 n ℚ_[l] := IsNilpotent.exp (s • A)
theorem w958366 (h : IsNilpotent A) (s t : ℚ_[l]) : ex A (s + t) = ex A s * ex A t := by
  rw [ex, add_smul]
  exact IsNilpotent.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t) (h.smul s) (h.smul t)
theorem w287139 : ex A 0 = 1 := by rw [ex, zero_smul, IsNilpotent.exp_zero]
theorem w881410 (h : IsNilpotent A) (e : s + t = 0) : ex A s * ex A t = 1 := by rw [← w958366 h, e, w287139]
theorem w354129 (h : IsNilpotent A) (e : A * (A * u) = 0) : ex A s * u = u + s • (A * u) := by
  obtain ⟨k, h⟩ := h
  rw [ex, IsNilpotent.exp_eq_sum (k := k + 2) (by rw [smul_pow, pow_add A, h, zero_mul, smul_zero]), Finset.sum_mul, Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by
      rw [smul_pow, pow_succ A, pow_succ A, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, e]; simp]
  simp [add_comm]
theorem w222813 (h : IsNilpotent A) : ∃ c : ℕ, ∀ (b : ℕ) s, ‖s‖ ≤ (l : ℝ) ^ b → ‖ex A s‖ ≤ (l : ℝ) ^ (c * (b + 1)) := by
  obtain ⟨k, h⟩ := h
  obtain ⟨c, e⟩ := pow_unbounded_of_one_lt (∑ i ∈ Finset.range k, ‖(i.factorial : ℚ)⁻¹ • A ^ i‖) (v596482 (l := l))
  refine ⟨c + k, fun b s p => ?_⟩
  rw [ex, IsNilpotent.exp_eq_sum (k := k) (by rw [smul_pow, h, smul_zero])]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i m => ?_
  rw [smul_pow, smul_comm, norm_smul, norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) p i) ((Finset.single_le_sum (fun _ _ => norm_nonneg _) m).trans e.le)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ v596482.le (by nlinarith [Finset.mem_range.1 m, Nat.zero_le (c * b)])
theorem w691652 (h : IsNilpotent A) (z : A ≠ 0) : ∃ c : ℕ, ∀ s, ‖ex A s‖ ≤ 1 → ‖s‖ ≤ (l : ℝ) ^ c := by
  obtain ⟨k, p, q⟩ : ∃ k, A * A ^ k ≠ 0 ∧ A * (A * A ^ k) = 0 := by_contra fun c => by
    obtain ⟨k, h⟩ := h
    have : ∀ k, A * A ^ k ≠ 0 := fun k => k.rec (by simpa using z) fun k i e => c ⟨k, i, by rwa [pow_succ'] at e⟩
    exact this k (by rw [h, mul_zero])
  obtain ⟨c, e⟩ := pow_unbounded_of_one_lt (‖A ^ k‖ / ‖A * A ^ k‖) (v596482 (l := l))
  refine ⟨c, fun s m => le_trans ((le_div_iff₀ (norm_pos_iff.2 p)).2 ?_) e.le⟩
  rw [← norm_smul, ← sub_eq_iff_eq_add'.2 (w354129 h q), sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans (max_le ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) m)) (norm_neg _).le)
theorem w524544 (h : ‖u - 1‖ < 1) : ‖u‖ ≤ 1 := (w244725 h).elim fun _ p => p.2.1
theorem w346673 (h : ‖u - 1‖ < 1) (h' : ‖v - 1‖ < 1) : ‖u * v - 1‖ < 1 := by
  rw [show u * v - 1 = u * (v - 1) + (u - 1) by noncomm_ring]
  exact (norm_add_le_max _ _).trans_lt (max_lt (((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (w524544 h))).trans_lt h') h)
theorem w860669 (h : ‖u - 1‖ < 1) (e : u * v = 1) : ‖v - 1‖ < 1 := by
  obtain ⟨w, p, -, q⟩ := w244725 h
  obtain rfl : w = v := by rw [← mul_one w, ← e, ← mul_assoc, mul_eq_one_comm.1 p, one_mul]
  rw [norm_sub_rev, show 1 - w = (u - 1) * w by rw [sub_mul, p, one_mul]]
  exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) q)).trans_lt h
variable (o : v364617 D M ε) {A : w427199 D.n ℚ_[l]} (h : IsNilpotent A)
def w803620 (b B : ℕ) : Subgroup (w154999 o) where
  carrier := {g | ∃ s, (‖s‖ ≤ (l : ℝ) ^ b ∧ ‖s‖ ≤ (l : ℝ) ^ B) ∧ ∀ t, ‖t‖ ≤ (l : ℝ) ^ B → ‖ex A (-t) * Q o g * ex A (s + t) - 1‖ < 1}
  one_mem' := ⟨0, by simp, fun t _ => by rw [map_one, mul_one, w881410 h (by ring), sub_self, norm_zero]; exact one_pos⟩
  mul_mem' := fun {g g'} ⟨s, p, q⟩ ⟨s', p', q'⟩ => ⟨s' + s, ⟨(norm_add_le_max _ _).trans (max_le p'.1 p.1),
    (norm_add_le_max _ _).trans (max_le p'.2 p.2)⟩, fun t m => by
      have := w346673 (q t m) (q' (s + t) ((norm_add_le_max _ _).trans (max_le p.2 m)))
      rwa [← mul_assoc, ← mul_assoc, mul_assoc _ (ex A (s + t)), w881410 h (by ring), mul_one, mul_assoc _ (Q o g), ← map_mul,
        ← add_assoc] at this⟩
  inv_mem' := fun {g} ⟨s, p, q⟩ => ⟨-s, by simpa using p, fun t m => w860669 (q (-s + t) ((norm_add_le_max _ _).trans
    (max_le (by simpa using p.2) m))) (by
      rw [← mul_assoc, ← mul_assoc, mul_assoc _ (ex A (s + _)), w881410 h (by ring), mul_one, mul_assoc _ (Q o g), ← map_mul,
        mul_inv_cancel, map_one, mul_one, w881410 h (by ring)])⟩
theorem w188902 {g : w154999 o} (m : g ∈ w803620 o h b B) : ∃ s, ‖s‖ ≤ (l : ℝ) ^ b ∧ ‖s‖ ≤ (l : ℝ) ^ B ∧ ‖Q o g * ex A s - 1‖ < 1 :=
  m.imp fun s p => ⟨p.1.1, p.1.2, by simpa [w287139] using p.2 0 (by simp)⟩
theorem v896483 (w537118 : w416950) (c : w102596 D) (M0 : 0 < M) {Z : w295602 D.n ℚ_[l]} (z : ε *ᵥ Z = Z) (h : IsNilpotent (ad D.L ℚ_[l] Z)) (z0 : Z ≠ 0) :
    ∃ c : ℕ, ∀ b B, b + c ≤ B → ∃ α : Fin (l ^ b) → w154999 o, (∀ j, α j ∈ w803620 o h (b + c) B) ∧
      ∀ j j', α j * (α j')⁻¹ ∈ w837581 o 1 → j = j' := by
  obtain ⟨c₀, e₀⟩ := w222813 h
  obtain ⟨c₁, e₁⟩ := w691652 h fun e => z0 (w304938 D.mem (e.trans (map_zero (w447472 D.L ℚ_[l])).symm))
  have p0 := zero_lt_one.trans (v596482 (l := l))
  have w450000 : ad D.L ℚ_[l] Z * (1 - ε) = 0 := ext_iff_mulVec.2 fun x => by
    rw [mul_sub, mul_one, ← o.pl.1.2.1, sub_mulVec, ← mulVec_mulVec, w605519, mulVec_neg, mulVec_mulVec, o.pl.1.2.1, ← mulVec_mulVec, z,
      sub_self, zero_mulVec]
  have w456038 : ∀ s, ex (ad D.L ℚ_[l] Z) s * (1 - ε) = 1 - ε := fun s => by rw [w354129 h (by rw [w450000, mul_zero]), w450000, smul_zero, add_zero]
  have w475049 : ∀ B s, ‖s‖ ≤ (l : ℝ) ^ B → ∃ g : w154999 o, ∀ t, ‖t‖ ≤ (l : ℝ) ^ B →
      ‖ex (ad D.L ℚ_[l] Z) (-t) * Q o g * ex (ad D.L ℚ_[l] Z) (s + t) - 1‖ < 1 := fun B s p => by
    obtain ⟨R, w575353, hR⟩ : ∃ R > 0, ∀ s, ‖s‖ ≤ (l : ℝ) ^ B → ‖ex (ad D.L ℚ_[l] Z) s‖ ≤ R := ⟨_, by positivity, e₀ B⟩
    have e : ad D.L ℚ_[l] (-s • Z) = -s • ad D.L ℚ_[l] Z := map_smul (w447472 D.L ℚ_[l]) _ _
    obtain ⟨α, m, q⟩ := w537118 D l M (-s • Z) c M0 o.w073250 (e ▸ h.smul _) (2 * R * R)⁻¹ (by positivity)
    rw [e] at q
    have k : ∀ t, ‖t‖ ≤ (l : ℝ) ^ B → ‖ex (ad D.L ℚ_[l] Z) (-t) * v083616 ℚ_[l] α * ex (ad D.L ℚ_[l] Z) (s + t) - 1‖ < 1 := fun t x => by
      rw [← w881410 h (show -t + -s + (s + t) = 0 by ring), w958366 h (-t), ← sub_mul, ← mul_sub]
      refine (norm_mul₃_le.trans (mul_le_mul (mul_le_mul (hR _ (by rwa [norm_neg])) ((w015743 (by positivity)).2 q).le (norm_nonneg _) w575353.le)
        (hR _ ((norm_add_le_max _ _).trans (max_le p x))) (norm_nonneg _) (by positivity))).trans_lt ?_
      field_simp; norm_num
    have i : v083616 ℚ_[l] α * v083616 ℚ_[l] α⁻¹ = 1 := by rw [← map_mul, mul_nonsing_inv _ (w823828 (w998394 m)), map_one]
    have y := k 0 (by simp)
    have y' := k (-s) (by rwa [norm_neg])
    rw [neg_zero, w287139, one_mul, add_zero] at y
    rw [neg_neg, add_neg_cancel, w287139, mul_one] at y'
    replace y' := w860669 y' (v := v083616 ℚ_[l] α⁻¹ * ex (ad D.L ℚ_[l] Z) (-s)) (by
      rw [← mul_assoc, mul_assoc _ _ (v083616 _ α⁻¹), i, mul_one, w881410 h (by ring)])
    obtain ⟨g, rfl⟩ := mk o ((w177809 o.pl).2 ⟨m, by
      rw [o.w067924 m, ← w456038 s, ← mul_assoc]; exact (norm_mul_le _ _).trans (mul_le_one₀ (w524544 y) (norm_nonneg _) (w603843 o.pl)), by
      rw [o.w067924 (w203602 m), ← w456038 (-s), ← mul_assoc]; exact (norm_mul_le _ _).trans (mul_le_one₀ (w524544 y') (norm_nonneg _) (w603843 o.pl))⟩)
    exact ⟨g, k⟩
  refine ⟨c₁, fun b B e => ?_⟩
  have nz : ∀ z : ℤ, ‖(z : ℚ_[l]) / l ^ (b + c₁)‖ = ‖(z : ℚ_[l])‖ * l ^ (b + c₁) := fun z => by
    rw [norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
  have n1 : ∀ z : ℤ, ‖(z : ℚ_[l]) / l ^ (b + c₁)‖ ≤ l ^ (b + c₁) := fun z =>
    (nz z).trans_le (mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one z))
  choose g hg using fun j : Fin (l ^ b) => w475049 B _ ((n1 j).trans (pow_le_pow_right₀ v596482.le e))
  refine ⟨g, fun j => ⟨_, ⟨n1 j, (n1 j).trans (pow_le_pow_right₀ v596482.le e)⟩, hg j⟩, fun j j' m => ?_⟩
  have y := hg j 0 (by simp)
  have y' := hg j' 0 (by simp)
  rw [neg_zero, w287139, one_mul, add_zero] at y y'
  have := e₁ (-(((j : ℤ) : ℚ_[l]) / l ^ (b + c₁)) + ((j' : ℤ) : ℚ_[l]) / l ^ (b + c₁)) (by
    have := w524544 (w346673 (w346673 (w860669 y (v := ex _ (-_) * Q o (g j)⁻¹) (by
      rw [← mul_assoc, mul_assoc (Q o _), w881410 h (add_neg_cancel _), mul_one, ← map_mul, mul_inv_cancel, map_one]))
      ((w978433.1 m).trans_lt (inv_lt_one_of_one_lt₀ (by simpa using v596482 (l := l))))) y')
    rwa [mul_assoc _ (Q o (g j)⁻¹), ← map_mul, inv_mul_cancel_left, ← mul_assoc, mul_assoc _ (Q o (g j')⁻¹), ← map_mul,
      inv_mul_cancel, map_one, mul_one, ← w958366 h] at this)
  rw [neg_add_eq_sub, ← sub_div, ← Int.cast_sub, nz, pow_add, ← mul_assoc, mul_le_iff_le_one_left (by positivity),
    ← le_div_iff₀ (by positivity), one_div, ← inv_pow, ← Padic.norm_p (p := l)] at this
  have := Int.eq_zero_of_abs_lt_dvd (w269440 this) (by
    have := j.2; have := j'.2
    rw [← Nat.cast_pow, abs_lt]; omega)
  omega
theorem w719260 (cn : w964983.w731612) (ch : v783488.w832119) (w925231 : w006228) (al : w655437) (n1 : w966260) (w595371 : w738794) (M0 : 0 < M) (w654583 : 3 ∣ M * l) :
    ∃ T : w534253 (w154999 o) (w295602 D.n ℝ), T.Ω = D.X ∧ T.w433119 = w433119 o ∧ ∀ a, T.Γ a = w837581 o (a + 1) ∧ T.F a = v208596 D (D.w499190 (M * l ^ (a + 1))) ∧
      T.w734571 a T.Ω ∧ T.w293545 a T.Ω = W.v426578 D := by
  obtain ⟨c, -⟩ := ch D
  have m0 : ∀ a, 0 < M * l ^ (a + 1) := fun a => Nat.mul_pos M0 (pow_pos v023688 _)
  have w894543 : ∀ a, 3 ∣ M * l ^ (a + 1) := fun a => w654583.trans (mul_dvd_mul_left _ (dvd_pow_self _ a.succ_ne_zero))
  choose r θ 𝒯 b using fun a => w925231 D _ (m0 a) (w894543 a)
  choose k G using fun a => w771673.w161120 (b a)
  have e : ∀ (g : w154999 o) γ, w430843 γ = g.1.1 → (∀ x, g • x = v089970 γ x) ∧ (w343542 g.1.1).map Complex.ofReal = γ.1.map Int.cast := fun g γ p =>
    ⟨fun x => (congrArg (w039537 · x) p).symm.trans (w442933 γ x), p ▸ Matrix.ext fun _ _ => by simp [w343542, w430843]⟩
  have F : ∀ a, w442744 D.X (fun g : w154999 o => D.w825404 ((w343542 g.1.1).map Complex.ofReal)) (w964983.P.w902096 D) (w837581 o a) = v208596 D (D.w499190 (M * l ^ a)) := fun a =>
    funext fun k => Set.ext fun f => and_congr_right fun _ => ⟨fun p γ m x q => by
      obtain ⟨g, u, v⟩ := w522173 (o := o) m
      rw [← (e g γ v.symm).1, ← (e g γ v.symm).2]; exact p g u x q, fun p g m x q => by
      obtain ⟨γ, u, v⟩ := w666600.1 m
      beta_reduce; rw [(e g γ v).1, (e g γ v).2]; exact p γ u x q⟩
  refine ⟨⟨D.X, fun a => w837581 o (a + 1), w433119 o, _, w964983.P.w902096 D, r, θ, 𝒯, k, fun g x => w430380 (v939934 g), fun g h x m =>
    (w692588 cn (w011259 (v939934 h)) m).imp_right fun p => Eq.trans ?_ (p _), fun a b e g m => ?_, fun _ _ => w098701, fun _ _ => w360859,
    fun _ _ _ p _ => w656817 p, w389507, fun r a b e g p _ => w860904 (by omega) p, fun r a => w343074 r _, fun g m x p q => ?_,
    fun g k f => w719392 cn w764984 w926741 c (w011259 (v939934 g)), fun a => (F _).symm ▸ G a, fun a x p y q u => ?_, n1, w595371⟩,
    rfl, rfl, fun a => ⟨rfl, F _, ?_⟩⟩
  · exact congrArg (D.w825404 · x) ((congrArg (Matrix.map · Complex.ofReal) (w932100 _ _)).trans (Matrix.map_mul (f := Complex.ofRealHom)))
  · simpa using w860904 (a := a + 1) (by omega) (w098701 (one_mem (w837581 o 0))) m
  · obtain ⟨γ, u, v⟩ := w666600.1 m
    rw [w771673.w403989 (w912113 (w894543 0) u) (one_mem _) p (by rw [← (e g γ v).1, q, w964983.P.v834731])] at v
    exact Subtype.ext (Units.ext (v.symm.trans w533388))
  · obtain ⟨γ, v, w⟩ := ((b a).sep x p y q).1 u
    obtain ⟨g, s, t⟩ := w522173 (o := o) v
    exact ⟨g, s, w.trans ((e g γ t.symm).1 x).symm⟩
  · have t := al D _ _ _ _ (m0 a) (w894543 a) (b a) ⊤ D.y₀ ⟨w964983.P.w350410, fun _ _ _ _ => trivial, fun _ _ => w889875⟩
    rwa [show w059429 (D.w499190 _) (D.v460018 ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact w308752 g n.1)
      fun y n => w771673.w884074 ⟨n, w889875⟩, w063846.w457948, inf_eq_right.2 fun _ _ => w889875] at t
theorem w542196 (W : Set (w295602 D.n ℝ)) : w557745 (w837581 o a) W = w059429 (D.w499190 (M * l ^ a)) W := Set.ext fun _ =>
  ⟨fun ⟨g, m, x, p, e⟩ => let ⟨γ, u, v⟩ := w666600.1 m; ⟨γ, u, x, p, e.trans ((congrArg (w039537 · x) v).symm.trans (w442933 γ x))⟩,
    fun ⟨γ, m, x, p, e⟩ => let ⟨g, u, v⟩ := w522173 (o := o) m; ⟨g, u, x, p, e.trans ((congrArg (w039537 · x) v).trans (w442933 γ x)).symm⟩⟩

theorem w959335 (cn : w964983.w731612) (ch : v783488.w832119) (w925231 : w006228) (al : w655437) (n1 : w966260) (w456038 : v575289) (w475049 : v952115) (w595371 : w738794) (sp : w234091.w792789) (w537118 : w416950)
    (ul : E7.w835103) (w007793 : w584708) (w653472 : w760297) (bdd : w028297) : w679278 := by
  intro D l _ M ε w233073 w654583 co w222759 pl Z w r z Δ E hx w617143 z0 h
  have o : v364617 D M ε := ⟨co, pl, ul D l M Fact.out w654583 co⟩
  have w079641 := (Fact.out : l.Prime).two_le
  obtain ⟨T, t1, t2, w823203⟩ := w719260 o cn ch w925231 al n1 w595371 (by omega) w222759
  obtain ⟨c, fx⟩ := w695490.v817048 (o := o) hx
  obtain ⟨S, hS⟩ := T.fin c 0
  obtain ⟨c₀, e₀⟩ := w222813 h
  obtain ⟨c₁, e₁⟩ := v896483 o w537118 (w597550 sp w233073) (by omega) w617143 h z0
  have m0 : ∀ a, 0 < M * l ^ (a + 1) := fun a => by positivity
  have w207706 : ∀ k f, D.w387038 3 k f → f ∈ T.F 0 k := fun k f p => (w823203 0).2.1 ▸ w771673.w618240 (w912113 (by simpa using w222759)) p
  have w579066 := E.pos.2.2.2.1
  have w996839 : w996839 T z w := ⟨w579066, fun i => w207706 _ _ (E.w357546 i), fun y n => Function.ne_iff.1 fun e : z y = 0 => (E.w030417 y (t1 ▸ n)).elim
    fun a h => h.1 (by rw [e, dotProduct_zero]), fun a k f p => by
      rw [(w823203 a).2.1] at p
      exact t1 ▸ (E.int _ k f (m0 a) p).imp fun P u => ⟨u.1, fun m => (u.2.1 m).1, u.2.2⟩,
    fun _ _ _ _ _ _ _ _ _ _ G i v w a _ b c => v511044.w432168 G i v w a b c, w456038, w475049⟩
  have w743629 : ∀ a W, T.w734571 a W → w734571 D (M * l ^ (a + 1)) W := fun a W s => by
    have : ∀ Y, w810138.F.v556251 D.X {f | ∃ k, D.w387038 (M * l ^ (a + 1)) k f} Y ↔ T.w056596 a Y := fun Y => by
      rw [w534253.w844588, w771673.w278335, (w823203 a).2.1, t1]
      exact and_congr_right fun _ => forall₃_congr fun _ _ _ => ⟨fun ⟨f, ⟨k, p⟩, q⟩ => ⟨k, f, p, q⟩, fun ⟨k, f, p, q⟩ => ⟨f, ⟨k, p⟩, q⟩⟩
    exact ⟨(this _).2 s.1, s.2.1, fun Y Y' p q => s.2.2 Y Y' ((this _).1 p) ((this _).1 q)⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * S.card * ((W.v426578 D).factorial * (2 * w + 1) ^ W.v426578 D) * Δ * M ^ D.n ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = K + (4 * c₀ + 1) * D.n ^ 2 + W.v426578 D ^ 2 + c₁ + 1 := ⟨_, rfl⟩
  refine ⟨(l + (1 + 2 * w)) * C ^ (W.v426578 D + 1), fun y v f B gy hf ⟨x, x1, w838305⟩ w684590 => ?_⟩
  obtain ⟨m, m1, w066881, w894543⟩ : ∃ m, 0 < m ∧ (v + w) * w + 1 < l ^ m ∧ l ^ m ≤ (v + 2) ^ (l + (1 + 2 * w)) := by
    refine ⟨_, Nat.succ_pos _, Nat.lt_pow_succ_log_self w079641 _, ?_⟩
    have p : ∀ k, k + 1 ≤ (v + 2) ^ k := fun k => Nat.lt_pow_self (by omega)
    rw [Nat.pow_succ', pow_add, pow_add, pow_one, two_mul, pow_add]
    exact Nat.mul_le_mul (by linarith [p l]) ((Nat.pow_log_le_self _ (by omega)).trans (le_trans (by nlinarith [Nat.zero_le (v * w * w)])
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (p w) (p w)))))
  rw [pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left w894543 _)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right v023688 (not_lt.1 fun lt => ?_)
  have w097175 : Monotone fun i => m * C ^ i := fun _ _ e => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) e)
  obtain ⟨j, w271445⟩ := w996839.ne x (t1 ▸ x1)
  obtain ⟨i, id, H⟩ := w682960 w996839 (t2 ▸ fx) hS w007793 (d := W.v426578 D) (Δ := fun a => Δ * (M * l ^ (a + 1)) ^ D.n ^ 2) (ℓ := fun i => c₀ * (m * C ^ i + 1))
    (U := fun i => w803620 o h (m * C ^ i) B) (y := y) (fun a R d C Y e δ => w771673.v453658 w653472 (T.w457948 a) R)
    (fun a => ⟨(w823203 a).2.2.1, (w823203 a).2.2.2, fun k f p => by_contra fun n => by
      rw [(w823203 a).2.1] at p
      rw [t1] at n
      exact (E.dim _ k _ f (m0 a) p (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
        (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt
        (Nat.lt_succ_self _)⟩)
    (fun a b e g p => p.imp fun s q => ⟨⟨q.1.1.trans (pow_le_pow_right₀ v596482.le (w097175 e)), q.1.2⟩, q.2⟩) (fun i g p => by
      have k : ∀ g ∈ w803620 o h (m * C ^ i) B, ‖Q o g‖ ≤ (l : ℝ) ^ (c₀ * (m * C ^ i + 1)) := fun g p => by
        obtain ⟨s, u, -, t⟩ := w188902 o h p
        rw [← mul_one (Q o g), ← w881410 h (add_neg_cancel s), ← mul_assoc]
        exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (w524544 t)).trans (e₀ _ _ (by rwa [norm_neg])))
      exact t2 ▸ ⟨k g p, k _ (inv_mem p)⟩)
    ((T.w457948 0).w779923.mul _ _ _ (w207706 _ _ hf) _ (w996839.w357546 j)) (by omega) ⟨x, t1 ▸ x1, mul_ne_zero w838305 w271445⟩ (t1 ▸ gy.1) (fun g p =>
      let ⟨s, _, u, t⟩ := w188902 o h p; mul_eq_zero_of_left (w684590 s _ g.2.1 u ((w015743 one_pos).1 t)) _) fun g a W s p n => by
      obtain ⟨r, q⟩ := (w539478 (o := o)).1 (bdd D l M ε w233073 w654583 co w222759 pl _ a W (w123760 g gy) (w743629 a W s) p (t1 ▸ n))
      refine ⟨r, fun α N B e s' u u' t => t2 ▸ q α ⟨N - a, B, ?_, ?_, Set.image_subset_iff.2 t⟩⟩
      · rw [show a + 1 + (N - a) = N + 1 by omega]; exact w743629 N B s'
      · rw [← w542196 o, ← (w823203 a).1]
        exact Set.Subset.antisymm ((w548684 le_rfl (u.trans w885309)).trans (w534253.w410016 s.1)) u'
  obtain ⟨b, hb⟩ : ∃ b, b = m * C ^ i := ⟨_, rfl⟩
  have w747348 : m ≤ b := hb ▸ Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  obtain ⟨b', e⟩ : ∃ b', b * C = (K + (2 * (c₀ * (b + 1)) + 1) * D.n ^ 2 + m * W.v426578 D ^ 2 + b') + c₁ := by
    obtain ⟨b', e⟩ := Nat.exists_eq_add_of_le (show K + (2 * (c₀ * (b + 1)) + 1) * D.n ^ 2 + m * W.v426578 D ^ 2 + c₁ ≤ b * C by
      have := Nat.mul_le_mul_right (D.n ^ 2) (show 2 * (c₀ * (b + 1)) + 1 ≤ b * (4 * c₀ + 1) by nlinarith)
      have := Nat.mul_le_mul_right (W.v426578 D ^ 2) w747348
      have := Nat.le_mul_of_pos_left (K + c₁) (show 0 < b by omega)
      rw [hC]; nlinarith)
    exact ⟨b', by omega⟩
  have e' : m * C ^ (i + 1) = b * C := by rw [hb, pow_succ, mul_assoc]
  obtain ⟨α, a1, a2⟩ := e₁ _ B ((e'.trans e).ge.trans ((w097175 (Nat.succ_le_succ id)).trans lt.le))
  refine (H _ α (by rwa [e', e]) (by rwa [(w823203 0).1])).not_gt ?_
  calc _ = K * l ^ ((2 * (c₀ * (b + 1)) + 1) * D.n ^ 2) * ((v + w) * w + 1) ^ W.v426578 D ^ 2 := by rw [hK, ← hb, mul_pow, pow_mul]; ring
    _ < l ^ K * l ^ ((2 * (c₀ * (b + 1)) + 1) * D.n ^ 2) * (l ^ m) ^ W.v426578 D ^ 2 := Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self w079641) (by positivity)) (Nat.pow_le_pow_left w066881.le _) (by positivity)
    _ ≤ _ := by rw [← pow_mul, ← pow_add, ← pow_add]; exact Nat.pow_le_pow_right v023688 (Nat.le_add_right _ _)

end w581521.w209888.w648785

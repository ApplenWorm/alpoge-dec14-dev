import P.M90699
import P.M53575
set_option autoImplicit false
noncomputable section
namespace w581521.w209888.w559729
open Matrix Set w581521.w476069.w473444
open IsNilpotent (exp)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A : w103826 n K} {g g' ω ω' ε : w427199 n K} {h s : w295602 n K} {c d : Fin n → ℤ}
variable (A ε) in
def w271790 : Set (w427199 n K) := {x | x ∈ w236054 A ∧ (1 - ε) * x = 1 - ε}
variable (K d) in
abbrev w333723 : w427199 n K := v777704 K fun a => d a ≠ 0
theorem w292199 (t : K) (g : w427199 n K) : v592540 (w333723 K d) (t • g) = t ^ (Finset.univ.filter fun a => d a ≠ 0).card * v592540 (w333723 K d) g := by
  rw [← one_mul g, ← smul_mul_assoc, w739174 w415353 (Or.inl (by rw [mul_smul_comm, mul_one, smul_mul_assoc, w415353])), one_mul, v592540,
    mul_smul_comm, mul_one, smul_mul_assoc, w415353, show t • w333723 K d + (1 - w333723 K d) = diagonal fun a => if d a ≠ 0 then t else 1 by
      ext a b; by_cases e : a = b <;> by_cases f : d b = 0 <;> simp [v777704, e, f], det_diagonal, Finset.prod_ite]
  simp
variable (A) in
def w193074 {t : K} (t0 : t ≠ 0) : AddSubgroup (Fin n → ℤ) where
  carrier := {c | v918804 t c ∈ w236054 A}
  zero_mem' := show v918804 t 0 ∈ w236054 A from w385504 (n := n) t ▸ one_mem _
  add_mem' := fun {a b} p q => show v918804 t (a + b) ∈ w236054 A from w434081 t0 a b ▸ mul_mem p q
  neg_mem' := fun {a} p => by
    obtain ⟨g, q, r⟩ := w454906 p
    rwa [← left_inv_eq_right_inv (by rw [w434081 t0, neg_add_cancel, w385504] : v918804 t (-a) * v918804 t a = 1) r] at q
variable (σ : w467740 A ε h d)
include σ
theorem w467740.eq : ε * w333723 K d = w333723 K d := Matrix.ext_of_mulVec_single fun b => by
  rw [← mulVec_mulVec, w333723, v777704, w665387]
  split_ifs with f
  · rw [one_smul, σ.v874003 (w441731 b) f]
  · rw [zero_smul, mulVec_zero]
theorem w467740.v734540 (w : ω ∈ w201609 A) : w333723 K d * ω = w333723 K d * ω * w333723 K d :=
  w950257 fun a b p q => σ.tow829584.w166224 w σ.w396367.1 a b (by rwa [not_not.1 q, sub_zero])
theorem w467740.w343542 (w : ω ∈ w201609 A) : ω * w333723 K d = w333723 K d * ω * w333723 K d :=
  w604639 fun a b p q => σ.tow829584.w166224 w σ.w396367.1 a b (by rwa [not_not.1 p, zero_sub, mem_singleton_iff, neg_eq_zero])
theorem w467740.v182749 (k : g ∈ w236054 A) (z : ∀ a b, d a = 0 → d b = 0 → (g - 1) a b = 0) : g ∈ w271790 A ε := by
  have e1 : (1 - ε) * (1 - w333723 K d) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, σ.eq, one_mul, sub_self, sub_zero]
  have e2 : (1 - w333723 K d) * (1 - ε) = 1 - ε := by rw [sub_mul, one_mul, mul_sub, σ.v734540 σ.w481399, ← σ.w343542 σ.w481399, σ.eq, mul_one, sub_self, sub_zero]
  have w694113 : (1 - ε) * (1 - ε) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, σ.idem, one_mul, sub_self, sub_zero]
  have w033666 : (1 - w333723 K d) * (g - 1) * (1 - w333723 K d) = 0 := Matrix.ext fun a b => by
    rw [w333723, v777704, ← diagonal_one, diagonal_sub, mul_diagonal, diagonal_mul, diagonal_one]
    by_cases p : d a = 0 <;> by_cases q : d b = 0 <;> simp [p, q, z, -Matrix.sub_apply]
  refine ⟨k, sub_eq_zero.1 ?_⟩
  rw [← mul_sub_one, ← w694113, mul_assoc, ((w581442 k (sub_mem (one_mem _) σ.w481399)).sub_right (.one_right _)).eq]
  calc _ = (1 - ε) * (1 - w333723 K d) * ((g - 1) * ((1 - w333723 K d) * (1 - ε))) := by rw [e1, e2]
    _ = (1 - ε) * ((1 - w333723 K d) * (g - 1) * (1 - w333723 K d)) * (1 - ε) := by simp only [mul_assoc]
    _ = 0 := by rw [w033666, mul_zero, zero_mul]
theorem w467740.w111164 (w : ω ∈ w201609 A) (z : ω * w333723 K d ≠ 0) : v592540 (w333723 K d) ω ≠ 0 := fun e => by
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 e
  have e1 := congrArg (w333723 K d *ᵥ ·) e
  simp only [mulVec_mulVec, mul_add, mul_sub, ← mul_assoc, w415353, mul_one, sub_self, add_zero, mulVec_zero] at e1
  rw [add_mulVec, e1, zero_add, sub_mulVec, one_mulVec, sub_eq_zero] at e
  rw [← σ.w343542 w, ← mulVec_mulVec, ← e] at e1
  exact z (by rw [← σ.eq, ← mul_assoc, σ.w397363 ω w v (by rw [e, mulVec_mulVec, σ.eq]) v0 e1, zero_mul])
theorem w467740.w536464 (a : w954675 A g) (f : ∀ s, w413139 A h s → g *ᵥ s = s) (p : c ∈ v593690 A d) : g ∈ w943200 K c {0} := by
  obtain ⟨s, k, e⟩ := σ.w648733 p
  exact w715779 (by rw [← e, a, f s k])
theorem w467740.w443571 (ex : w926680.w507658) (a1 : w954675 A g) (e : g * g' = 1) (a2 : ∀ ω ∈ w201609 A, Commute ω g) (f : ∀ s, w413139 A h s → g *ᵥ s = s) :
    ∃ ω : Fin n → w427199 n K, (∀ a, ω a ∈ w201609 A ∧ v592540 (w333723 K d) (ω a) ≠ 0 ∧ (d a = 0 → ω a = 1) ∧ g *ᵥ ε *ᵥ Pi.single a 1 = ω a *ᵥ ε *ᵥ Pi.single a 1) ∧
      ∀ i a b, A (Pi.single i 1) a b ≠ 0 → v592540 (w333723 K d) (ω a) = v592540 (w333723 K d) (ω i) * v592540 (w333723 K d) (ω b) := by
  have l := σ.tow829584
  have w321856 : ∀ ω ∈ w201609 A, ∀ y, g *ᵥ ω *ᵥ y = ω *ᵥ g *ᵥ y := fun ω w y => by rw [mulVec_mulVec, ← (a2 ω w).eq, mulVec_mulVec]
  have w221971 : ∀ y, ε *ᵥ ε *ᵥ y = ε *ᵥ y := fun y => by rw [mulVec_mulVec, σ.idem]
  have : ∀ a, ∃ ω ∈ w201609 A, v592540 (w333723 K d) ω ≠ 0 ∧ (d a = 0 → ω = 1) ∧ ∀ y ∈ w654877 A d (· a), g *ᵥ ε *ᵥ y = ω *ᵥ ε *ᵥ y := fun a => by
    by_cases z : d a = 0
    · refine ⟨1, one_mem _, by rw [w198713 w415353]; exact one_ne_zero, fun _ => rfl, fun y p => ?_⟩
      rw [one_mulVec]
      exact Submodule.span_induction (p := fun v _ => g *ᵥ v = v) (by rintro _ ⟨ω, w, s, k, rfl⟩; rw [w321856 ω w, f s k]) (mulVec_zero _)
        (fun _ _ _ _ p q => by rw [mulVec_add, p, q]) (fun _ _ _ p => by rw [mulVec_smul, p])
        (σ.w883369 _ (w221971 y) (by rw [w308977 σ.w481399, σ.v665726.2 (z ▸ w719129.1 p d σ.w396367), mulVec_zero]))
    have r := (σ.v485831 ex one_ne_zero z).1
    obtain ⟨ω, w, q⟩ := r _ (w788610 (fun c => σ.w536464 a1 f) (w441731 a))
    refine ⟨ω, w, σ.w111164 w fun y => ?_, fun y => (z y).elim, fun y p => ?_⟩
    · have := congrArg (fun B => g' *ᵥ B *ᵥ Pi.single a 1) y
      simp only [← mulVec_mulVec, v777704, w665387, if_pos z, one_smul, ← q, zero_mulVec, mulVec_zero] at this
      rw [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec] at this
      simpa using this
    · obtain ⟨φ, u, v⟩ := r y p
      rw [σ.v874003 p z, v, w321856 φ u, q, l.w155052 u w]
  choose ω w247127 w187560 w850106 w392929 using this
  refine ⟨ω, fun a => ⟨w247127 a, w187560 a, w850106 a, w392929 a _ (w441731 a)⟩, fun i a b z => ?_⟩
  by_cases k : d i = 0 ∧ d b = 0
  · rw [w850106 i k.1, w850106 b k.2, w850106 a (by rw [σ.w396367.1 i a b z, k.1, k.2, add_zero]), w198713 w415353, one_mul]
  have w223984 : A (Pi.single i 1) *ᵥ Pi.single b 1 ∈ w654877 A d (· a) := w497292 (w441731 i) (w441731 b) fun c p => (p.1 i a b z).symm
  have y2 : ε *ᵥ A (Pi.single i 1) *ᵥ Pi.single b 1 = A (Pi.single i 1) *ᵥ Pi.single b 1 := (not_and_or.1 k).elim
    (fun k => by rw [mulVec_mulVec, ← l.w112261 σ.w481399, σ.v874003 (w441731 i) k]) fun k => by rw [← w308977 σ.w481399, σ.v874003 (w441731 b) k]
  have w501625 : A (ε *ᵥ Pi.single i 1) *ᵥ ε *ᵥ Pi.single b 1 = A (Pi.single i 1) *ᵥ Pi.single b 1 := by
    rw [l.w112261 σ.w481399, ← mulVec_mulVec, w308977 σ.w481399, y2, y2]
  have w822701 := a1.w059037 (ε *ᵥ Pi.single i 1) (ε *ᵥ Pi.single b 1)
  rw [w392929 i _ (w441731 i), w392929 b _ (w441731 b), l.w112261 (w247127 i), ← mulVec_mulVec, w308977 (w247127 b), w501625, ← y2, w392929 a _ w223984, y2, mulVec_mulVec _ (ω i),
    ← sub_eq_zero, ← sub_mulVec] at w822701
  have := σ.w397363 _ (sub_mem (w247127 a) (mul_mem (w247127 i) (w247127 b))) _ y2 (fun y => z (by simpa using congrFun y a)) w822701
  rw [sub_mul, sub_eq_zero] at this
  have q : ∀ ω, v592540 (w333723 K d) (ω * ε) = v592540 (w333723 K d) ω := fun ω => by rw [v592540, mul_assoc, mul_assoc, σ.eq, v592540, mul_assoc]
  rw [← q, this, q, w739174 w415353 (Or.inl (σ.v734540 (w247127 i)))]
theorem w467740.v639631 (a : w954675 A g) (e : g * g' = 1) (z : g *ᵥ h = h) {f : Fin n → Fin n} (p : ∀ a, g a (f a) ≠ 0) (k : w413139 A h s)
    (q : A s = w833574 K c) : A (g *ᵥ s) = w833574 K (c ∘ f) := by
  have r := a s
  rw [q] at r
  obtain ⟨c', q'⟩ := σ.w471465 _ ⟨w055904 e r, fun b y => by
    have : A h *ᵥ g' *ᵥ b = 0 := by
      rw [← one_mulVec (A h *ᵥ _), ← mul_eq_one_comm.1 e, ← mulVec_mulVec, a.w059037, z, mulVec_mulVec b, e, one_mulVec, y, mulVec_zero]
    rw [← one_mulVec b, ← e, ← mulVec_mulVec, ← a.w059037, k.2 _ this, mulVec_zero]⟩
  rw [q'] at r ⊢
  refine congrArg _ (funext fun s => ?_)
  have := w536605 r s (f s)
  rw [w833574, w833574, mul_diagonal, diagonal_mul, mul_comm] at this
  exact (Int.cast_injective (mul_right_cancel₀ (p s) this)).symm
end
theorem w982220 {K : Type} [NormedField K] {a b : w427199 n K} {c c' : ℝ} (p : w732326 c a) (q : w732326 c' b) : w732326 (n * (c * c')) (a * b) := fun i j => by
  rw [Matrix.mul_apply]
  simpa using norm_sum_le_of_le Finset.univ fun k _ => norm_mul_le_of_le (p i k) (q k j)

variable {p : ℕ} [Fact p.Prime] {A : w103826 n ℚ_[p]} {ε : w427199 n ℚ_[p]} {h : w295602 n ℚ_[p]} {d : Fin n → ℤ} (σ : w467740 A ε h d) (ex : w926680.w507658)
include σ ex
theorem w467740.tor {ι : Type} {m m' : ι → w427199 n ℚ_[p]} (a : ∀ i, w954675 A (m i) ∧ m i * m' i = 1 ∧ (∀ ω ∈ w201609 A, Commute ω (m i)) ∧
    ∀ s, w413139 A h s → m i *ᵥ s = s) (b : w989057 fun i => (1 - ε) * m i) :
    ∃ c : ι → Fin n → ℤ, (∀ i, v918804 (p : ℚ_[p]) (c i) ∈ w271790 A ε) ∧ w989057 fun i => v918804 (p : ℚ_[p]) (-c i + -c i) * m i := by
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have : ∀ a, ∃ η ∈ v593690 A d, η ∈ w193074 A p0 ∧ ∀ c ∈ v593690 A d, 2 * ∑ b, η b * c b = c a * ∑ b, η b * η b ∧ (∑ b, η b * η b = 0 → c a = 0) :=
    fun a => by
      by_cases z : d a = 0
      · exact ⟨0, zero_mem _, zero_mem _, fun c q => by simp [q.2 a z]⟩
      obtain ⟨η, w087246, w105579, w358612, w862949⟩ := (σ.v485831 ex p0 z).2
      exact ⟨η, w087246, w358612, fun c q => ⟨w862949 c q, fun y => by
        have := (Finset.sum_mul_self_eq_zero_iff _ _).1 y a (Finset.mem_univ a); omega⟩⟩
  choose η h1 h2 h3 using this
  obtain ⟨C, hC⟩ := v189190 _ η h1 (fun c q a => h3 a c q) (Finset.univ.filter fun a => d a ≠ 0).card
  choose ω w247127 w187560 using fun i => σ.w443571 ex (a i).1 (a i).2.1 (a i).2.2.1 (a i).2.2.2
  choose k hk using fun i => hC (fun a => (v592540 (w333723 _ d) (ω i a)).valuation) ⟨fun s a b z => by
    simp only [w187560 i s a b z, Padic.valuation_mul (w247127 i s).2.1 (w247127 i b).2.1], fun a z => by
      simp only [(w247127 i a).2.2.1 z, w198713 w415353, Padic.valuation_one]⟩
  have c1 : ∀ i, ∑ a, k i a • η a ∈ v593690 A d := fun i => sum_mem fun a _ => zsmul_mem (h1 a) _
  have c2 : ∀ i, ∑ a, k i a • η a ∈ w193074 A p0 := fun i => sum_mem fun a _ => zsmul_mem (h2 a) _
  obtain ⟨c, hc⟩ : ∃ c : ι → Fin n → ℤ, ∀ i, ∑ a, k i a • η a = c i := ⟨_, fun _ => rfl⟩
  simp only [hc] at c1 c2 hk
  refine ⟨c, fun i => σ.v182749 (c2 i) fun s t y _ => by simp [v918804, diagonal_apply, one_apply, (c1 i).2 s y], fun s t => ?_⟩
  have e : ∀ i, (v918804 (p : ℚ_[p]) (-c i + -c i) * m i) s t = (p : ℚ_[p]) ^ (-(2 * c i t)) * m i s t := fun i => by
    rw [v918804, diagonal_mul]
    by_cases y : c i s - c i t = 0
    · rw [Pi.add_apply, Pi.neg_apply, sub_eq_zero.1 y, two_mul, neg_add]
    · rw [σ.w536464 (a i).1 (a i).2.2.2 (c1 i) s t y, mul_zero, mul_zero]
  have f := fun i => congrFun (w247127 i t).2.2.2 s
  simp only [e]
  by_cases z : d t = 0
  · convert add_mem (w108655 (ε s t)) (b s t) using 2 with i
    have := f i
    rw [(w247127 i t).2.2.1 z, one_mulVec, mulVec_mulVec, ← ((a i).2.2.1 ε σ.w481399).eq, mulVec_single_one, mulVec_single_one] at this
    rw [(c1 i).2 t z, Pi.add_apply]
    beta_reduce
    rw [sub_mul, one_mul, Matrix.sub_apply, show (ε * m i) s t = ε s t from this]
    simp
  have w314287 := Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ t, z⟩ : t ∈ Finset.univ.filter fun a => d a ≠ 0)
  have q : ∀ ω, v592540 (w333723 ℚ_[p] d) (ω * w333723 _ d) = v592540 (w333723 _ d) ω := fun ω => by rw [v592540, mul_assoc, mul_assoc, w415353, v592540, mul_assoc]
  convert w115587 ((w201609 A).toSubmodule.map (LinearMap.mulRight ℚ_[p] (w333723 _ d))) (δ := v592540 (w333723 _ d)) (Continuous.matrix_det
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add continuous_const)) w314287 w292199
    (by rintro _ ⟨x, x1, rfl⟩ y; exact (q x).trans_ne (σ.w111164 x1 y)) (g := fun i => (p : ℚ_[p]) ^ (-(2 * c i t)) • (ω i t * w333723 _ d))
    (fun i => Submodule.smul_mem _ _ ⟨_, (w247127 i t).1, rfl⟩) ⟨p ^ C, fun i => ?_⟩ s t using 2 with i
  · have := f i
    rw [σ.v874003 (w441731 t) z, mulVec_single_one, mulVec_single_one] at this
    beta_reduce
    rw [Matrix.smul_apply, w333723, v777704, mul_diagonal, if_pos z, mul_one, show m i s t = ω i t s t from this, smul_eq_mul]
  have y := pow_ne_zero (Finset.univ.filter fun a => d a ≠ 0).card (zpow_ne_zero (-(2 * c i t)) p0)
  have := hk i w314287 t
  show ‖v592540 _ _‖ ≤ _
  rw [w292199, q, Padic.norm_eq_zpow_neg_valuation (mul_ne_zero y (w247127 i t).2.1), Padic.valuation_mul y (w247127 i t).2.1, Padic.valuation_pow,
    Padic.valuation_zpow, Padic.valuation_p]
  exact zpow_le_zpow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos) (by linarith)
theorem w467740.v537254 (fx : w123404) (G : Subgroup (w427199 n ℚ_[p])ˣ) (g1 : ∀ g ∈ G, w954675 A g.1 ∧ ∀ ω ∈ w201609 A, Commute ω g.1)
    (g2 : ∀ g : (w427199 n ℚ_[p])ˣ, g.1 ∈ w271790 A ε → g ∈ G) (w731638 : w989057 fun g : G => (1 - ε) * g.1.1) :
    ∃ C : ℝ, ∀ Δ ≤ G, (∃ R, ∀ g ∈ Δ, w732326 R g.1) → ∃ x ∈ w271790 A ε, ∃ x', x * x' = 1 ∧ ∀ g ∈ Δ, w732326 C (x * g.1 * x') := by
  have l := σ.tow829584
  have un : ∀ x ∈ w271790 A ε, ∃ g : G, g.1.1 = x := fun x a => let ⟨y, _, e⟩ := w454906 a.1
    ⟨⟨⟨x, y, e, mul_eq_one_comm.1 e⟩, g2 _ a⟩, rfl⟩
  obtain ⟨P, u, u', m, v, v', fin, bu, bv, c⟩ := l.w641148 σ.w779923 G (fun g a => (g1 g a).1) fun j z s => by
    have k := (w149752 σ.w396367.1 z).smul s
    obtain ⟨g, e⟩ := un _ ⟨w712242 (w149752 σ.w396367.1 z) s, by
      obtain ⟨c, e, -⟩ := w422105 k
      have : (1 - ε) * s • A (Pi.single j 1) = 0 := by rw [mul_smul_comm, sub_mul, one_mul, ← l.w112261 σ.w481399, σ.v874003 (w441731 j) z, sub_self, smul_zero]
      rw [e, mul_add, mul_add, ← mul_assoc, ← mul_assoc, this, mul_one, zero_mul, zero_mul, add_zero, add_zero]⟩
    exact ⟨g.1, g.2, by rw [e, map_smul]⟩
  choose U hU using fun g => un _ (σ.v182749 (Submonoid.subset_closure (l.v222264 (c g).hu.1 (w957530 (c g).hu.2.1))) fun a b y z =>
    (c g).hu.2.1 a b (by simp [y, z]))
  choose V hV using fun g => un _ (σ.v182749 (Submonoid.subset_closure (l.v222264 (c g).w573381.1 (w957530 (c g).w573381.2.1))) fun a b y z =>
    (c g).w573381.2.1 a b (by simp [y, z]))
  have hm : ∀ g : G, w954675 A g.1.1 := fun g => (g1 _ g.2).1
  have w136914 : ∀ g : G, g.1.1 * g⁻¹.1.1 = 1 := fun g => g.1.mul_inv
  have w222759 : ∀ a b : G, (a * b).1.1 = a.1.1 * b.1.1 := fun _ _ => rfl
  have w941228 : ∀ g, ((U g)⁻¹ * ((P g).1 * g * (P g).2) * V g).1.1 *ᵥ h = h := fun g => by
    have e : ((U g)⁻¹ * ((P g).1 * g * (P g).2) * V g).1.1 = m g := by
      rw [w222759, w222759, (c g).eq, hV, ← hU, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (w136914 _), one_mul, mul_assoc, mul_eq_one_comm.1 (c g).w573381.2.2,
        mul_one]
    generalize (U g)⁻¹ * ((P g).1 * g * (P g).2) * V g = w at e
    have : w.1.1 * A h = A h * w.1.1 := by
      rw [e, σ.w779923]; ext a b
      rw [w833574, mul_diagonal, diagonal_mul]
      by_cases z : d a = d b
      · rw [z, mul_comm]
      · rw [(c g).hm a b z, mul_zero, zero_mul]
    exact sub_eq_zero.1 (l.inj (by rw [map_sub, sub_eq_zero]; exact w.1.isUnit.mul_right_cancel ((hm w h).symm.trans this)))
  have : ∀ f : Fin n → Fin n, ∃ r : G, ∀ w : G, w.1.1 *ᵥ h = h → (∀ a, w.1.1 a (f a) ≠ 0) → ∀ s, w413139 A h s → (r⁻¹ * w).1.1 *ᵥ s = s :=
    fun f => by
      by_cases k : ∃ r : G, r.1.1 *ᵥ h = h ∧ ∀ a, r.1.1 a (f a) ≠ 0
      · obtain ⟨r, r1, r2⟩ := k
        refine ⟨r, fun w a b s k => ?_⟩
        obtain ⟨c, q⟩ := σ.w471465 s k
        rw [w222759, ← mulVec_mulVec, show w.1.1 *ᵥ s = r.1.1 *ᵥ s from sub_eq_zero.1 (l.inj (by
          rw [map_sub, σ.v639631 (hm w) (w136914 w) a b k q, σ.v639631 (hm r) (w136914 r) r1 r2 k q, sub_self])), mulVec_mulVec,
          mul_eq_one_comm.1 (w136914 r), one_mulVec]
      · exact ⟨1, fun w a b => (k ⟨w, a, b⟩).elim⟩
  choose r hr using this
  have : ∀ (w : G) a, ∃ b, w.1.1 a b ≠ 0 := fun w a => by
    by_contra! z
    have := w536605 (w136914 w) a a
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun b _ => by rw [z, zero_mul], one_apply_eq] at this
    exact zero_ne_one this
  choose f hf using this
  obtain ⟨w, hw⟩ : ∃ w : G → G, ∀ g, (U g)⁻¹ * ((P g).1 * g * (P g).2) * V g = w g := ⟨_, fun _ => rfl⟩
  simp only [hw] at w941228
  obtain ⟨t, t1, t2⟩ := σ.tor ex (m := fun g => ((r (f (w g)))⁻¹ * w g).1.1) (fun g => ⟨hm _, w136914 _, (g1 _ (Subtype.mem _)).2,
    hr _ _ (w941228 g) (hf _)⟩) fun a b => let ⟨C, e⟩ := w731638 a b; ⟨C, fun g => e _⟩
  choose T hT using fun g => un _ (t1 g)
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have bi : ∀ {F : G → G}, w989057 (fun g => (F g).1.1) → w989057 fun g => (F g)⁻¹.1.1 := fun b => l.w025222 (fun _ => hm _) (fun _ => w136914 _) b
  obtain ⟨a, b, w925231, w128421, e⟩ : ∃ a b : G → G, w989057 (fun g => (a g).1.1) ∧ w989057 (fun g => (b g).1.1) ∧ ∀ g, g = a g * T g ^ 2 * b g := by
    refine ⟨fun g => (P g).1⁻¹ * U g * r (f (w g)), fun g => (T g)⁻¹ * (T g)⁻¹ * ((r (f (w g)))⁻¹ * w g) * (V g)⁻¹ * (P g).2⁻¹,
      ((bi (.fin (fin.image fun q => q.1.1.1) fun g => ⟨_, ⟨g, rfl⟩, rfl⟩)).mul (funext hU ▸ bu)).mul
        (.fin (finite_range fun f => (r f).1.1) fun g => ⟨_, rfl⟩), w989057.mul (w989057.mul ?_ (bi (funext hV ▸ bv)))
        (bi (.fin (fin.image fun q => q.2.1.1) fun g => ⟨_, ⟨g, rfl⟩, rfl⟩)), fun g => ?_⟩
    · convert t2 using 2 with g
      rw [← w434081 p0, left_inv_eq_right_inv (by rw [hT, w434081 p0, neg_add_cancel, w385504] : v918804 _ (-t g) * (T g).1.1 = 1) (w136914 _)]
      rfl
    · beta_reduce
      generalize r (f (w g)) = R
      rw [← hw]; group
  obtain ⟨C1, w087246⟩ := w548654.1 w925231
  obtain ⟨w171972, w105579⟩ := w548654.1 (bi w925231)
  obtain ⟨w534748, w358612⟩ := w548654.1 w128421
  obtain ⟨w790561, w862949⟩ := w548654.1 (bi w128421)
  obtain ⟨C, hC⟩ := fx _ n G (max (max C1 w171972) (max w534748 w790561)) fun g k => ⟨_, (a ⟨g, k⟩).2, _, (T ⟨g, k⟩).2, _, (b ⟨g, k⟩).2,
    hT _ ▸ isDiag_diagonal _, congrArg Subtype.val (e ⟨g, k⟩), fun i j => le_max_of_le_left (le_max_of_le_left (w087246 _ i j)),
    fun i j => le_max_of_le_left (le_max_of_le_right (w105579 _ i j)), fun i j => le_max_of_le_right (le_max_of_le_left (w358612 _ i j)),
    fun i j => le_max_of_le_right (le_max_of_le_right (w862949 _ i j))⟩
  refine ⟨n * (n * (n * (w790561 * w171972) * C) * (n * (C1 * w534748))), fun Δ k R => ?_⟩
  obtain ⟨z, w617143, w020316⟩ := hC Δ k R
  obtain ⟨y, rfl⟩ : ∃ y : G, z = y⁻¹.1 := ⟨⟨z, w617143⟩⁻¹, rfl⟩
  obtain ⟨x, x1, w838305⟩ := (hm (b y)⁻¹).v665522 (w136914 _) (mul_mem (t1 y).1 (t1 y).1)
  have e1 : ((b y)⁻¹ * (T y * T y) * b y).1.1 = x := by rw [w222759, w222759, w222759, hT, w838305, mul_assoc, mul_eq_one_comm.1 (w136914 _), mul_one]
  refine ⟨_, ⟨e1 ▸ x1, ?_⟩, _, w136914 ((b y)⁻¹ * (T y * T y) * b y), fun g q => ?_⟩
  · have cm := fun g : G => ((g1 _ g.2).2 _ (sub_mem (one_mem _) σ.w481399)).eq
    rw [w222759, w222759, w222759, hT, ← mul_assoc, ← mul_assoc, cm, mul_assoc _ (1 - ε), ← mul_assoc (1 - ε), (t1 y).2, (t1 y).2, mul_assoc, cm,
      ← mul_assoc, mul_eq_one_comm.1 (w136914 _), one_mul]
  · convert w982220 (w982220 (w982220 (w862949 y) (w105579 y)) (w020316 g q)) (w982220 (w087246 y) (w358612 y)) using 1
    have : ∀ a T b x : G, b⁻¹ * (T * T) * b * x * (b⁻¹ * (T * T) * b)⁻¹ =
        b⁻¹ * a⁻¹ * ((a * T ^ 2 * b)⁻¹⁻¹ * x * (a * T ^ 2 * b)⁻¹) * (a * b) := fun a T b x => by
      simp only [pow_two, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    have := this (a y) (T y) (b y) ⟨g, k q⟩
    rw [← e y] at this
    exact congrArg (fun g : G => g.1.1) this

end w581521.w209888.w559729

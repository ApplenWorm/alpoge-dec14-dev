import P.M67650
import P.M31849

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w421579
open Matrix Polynomial
open L (w954675)
open E (w870640)
open w926680 (w871141)

theorem w739387 {n l : ℕ} [Fact l.Prime] {x : Fin n → ℚ_[l]} {z : ℚ_[l]} {t : ℝ} {m : ℕ} (ht : t * l ^ m < l)
    (H : ∀ s, 0 ≤ s → (∀ i, ‖x i‖ ≤ s) → ‖z‖ ≤ t * s) {s : ℝ} (s0 : 0 ≤ s) (h : ∀ i, ‖x i‖ ≤ s) : ‖z‖ ≤ ((l : ℝ) ^ m)⁻¹ * s := by
  have w702372 : (0 : ℝ) < l := Nat.cast_pos.2 (Fact.out : l.Prime).pos
  by_cases e : x = 0
  · exact ((H 0 le_rfl fun i => by simp [e]).trans_eq (mul_zero t)).trans (by positivity)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 e
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (‖x ·‖) ⟨i, Finset.mem_univ i⟩
  have p : 0 < ‖x j‖ := (norm_pos_iff.2 hi).trans_le (hj i (Finset.mem_univ i))
  have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (z / x j) (-m)).2 (by
    rw [norm_div, zpow_add_one₀ w702372.ne', _root_.zpow_neg, zpow_natCast, ← div_eq_inv_mul]
    exact ((div_le_iff₀ p).2 (H _ p.le fun i => hj i (Finset.mem_univ i))).trans_lt ((lt_div_iff₀ (by positivity)).2 ht))
  rw [norm_div, div_le_iff₀ p, _root_.zpow_neg, zpow_natCast] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h j) (by positivity))

section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K] (v : Val K)
def w871030 (h : w295602 n K) (r : ℝ) (g : w427199 n K) : Prop :=
  ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → v080436 v s x → ∃ y ∈ lo L h i, v080436 v s y ∧ v080436 v (|r| * s) (g *ᵥ x - y)
variable {L v} {g : GL (Fin n) K} {h : w295602 n K} {r : ℝ}
theorem w037980 : g ∈ w646443 L v h r ↔ (w779333 v 1 g.1 ∧ w871030 L v h r g.1) ∧ w779333 v 1 g⁻¹.1 ∧ w871030 L v h r g⁻¹.1 := Submonoid.mem_units_iff _ _
theorem w296541 : g ∈ w943703 L v r ↔ g ∈ G L K ∧ (w779333 v 1 g.1 ∧ w779333 v |r| (g.1 - 1)) ∧ w779333 v 1 g⁻¹.1 ∧ w779333 v |r| (g⁻¹.1 - 1) :=
  Subgroup.mem_inf.trans (and_congr_right' (Submonoid.mem_units_iff _ _))
theorem w548899 {a : Type} {x y : a → K} (p : v080436 v r x) (q : v080436 v r y) : v080436 v r (x - y) := by
  rw [sub_eq_add_neg]; exact v080436.add p fun i => by simpa using q i
end

variable {D D₁ : w063846} {F : w870640} {ε : w427199 D.n ℂ} {q : ℕ} (b : w708367 D D₁ F ε q)
section
variable {K : Type} [Field K] {v : Val K}
theorem w506648 {r : ℝ} (w575353 : 0 ≤ r) {A : w427199 D.n K} (h : w779333 v r A) : w779333 v r (b.ext K A) := fun i j => by
  rw [w708367.ext, Matrix.sum_apply]
  refine v660036 _ w575353 fun k _ => ?_
  simpa only [one_mul, mul_one] using ((show w779333 v 1 (w622489 K (b.O k * b.ι)) from fun _ _ => w579807 v _).mul h one_pos.le w575353).mul
    (show w779333 v 1 (w622489 K (b.X k)) from fun _ _ => w579807 v _) (by positivity) one_pos.le i j
theorem w172349 (A : w427199 D.n K) : b.ext K A - 1 = b.ext K (A - 1) := by
  have := congrArg (Int.castRingHom K).mapMatrix b.one.1
  rw [map_one, map_sum] at this
  rw [← this, w708367.ext, w708367.ext, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, RingHom.mapMatrix_apply, v817012]; rfl
end

variable {l : ℕ} [Fact l.Prime] {v : v921748 l}
theorem w216938 (hε : ε ∈ w481399 D.L ℂ) {k : w427199 D.n ℚ_[l]} {k₁ : w427199 D₁.n ℚ_[l]}
    (e : ∀ σ : w509195, b.J'.map σ * k₁.map v.κ = k.map v.κ * b.J'.map σ) (w674330 : w779333 (w972854 l) 1 k₁) {h : w295602 D₁.n ℚ_[l]} {h₀ : w295602 D.n ℂ}
    (hc : ∀ σ : w509195, b.J'.map σ *ᵥ (v.κ ∘ h) = 0 ∨ ∃ ρ, v.v821721 ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ h) = ρ ∘ h₀) {r B : ℝ} {c m : ℕ}
    (f : w871030 D.L v.toVal h₀ r (k.map v.κ)) (z : w873665 D₁.L c h) (w858269 : 0 ≤ B)
    (g : ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad D₁.L ℂ (v.κ ∘ h)}, w779333 v.toVal B π ∧ ∀ i, ∀ y ∈ wt D₁.L (v.κ ∘ h) i,
      (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = 0))
    (N : B * (l ^ q.factorization l * (|r| * l ^ q.factorization l)) * l ^ m < l) : w871030 D₁.L (w972854 l) h ((l : ℝ) ^ m)⁻¹ k₁ := by
  intro i x w382937 s s0 lx
  obtain ⟨π, p1, p2, w042049⟩ := g {j | ¬ j ≤ i}
  rw [Algebra.adjoin_singleton_eq_range_aeval] at p1
  obtain ⟨p, p1⟩ := p1
  obtain ⟨π, rfl⟩ : ∃ π' : w427199 D₁.n ℚ_[l], π'.map v.κ = π := ⟨_, by rw [w149089, v620471]; exact p1⟩
  have l1 : (1 : ℝ) ≤ l ^ m := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)
  have A : v080436 (w972854 l) (((l : ℝ) ^ m)⁻¹ * s) (π *ᵥ k₁ *ᵥ x) := fun j => w739387 N (fun s s0 lx => by
    have : ∀ σ : w509195, ∃ y ∈ lo D.L (b.J'.map σ *ᵥ (v.κ ∘ h)) i, v080436 v.toVal (|r| * (l ^ q.factorization l * s))
        (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y) := fun σ => by
      have a1 := w454697 (hom b hε σ _) (w396320 v.κ w382937)
      have a2 := (w566889 v b.w910061.2.1 b.rat.2.2.2.1 σ).v821038 (w106565.2 lx) (by positivity) s0
      generalize b.J'.map σ *ᵥ (v.κ ∘ x) = u at a1 a2
      rcases hc σ with c0 | ⟨ρ, d, c0⟩ <;> rw [c0] at a1 ⊢
      · refine ⟨_, w454697 (A := k.map v.κ) (by simp [w581521.L.w611040]) a1, fun j => ?_⟩
        rw [sub_self, Pi.zero_apply, map_zero]; positivity
      · obtain ⟨y, w223984, -, y2⟩ := f i (ρ.symm ∘ u) (by simpa only [show ρ.symm ∘ ρ ∘ h₀ = h₀ from w454989 ρ.symm h₀] using w396320 ρ.symm a1) _
          (by positivity) ((w717835 (w239863 d)).2 a2)
        exact ⟨_, w396320 ρ w223984, by simpa only [w920045, v481252, w933837 d, w454989] using (w717835 d).2 y2⟩
    choose y w223984 y2 using this
    have E : v.κ ∘ (π *ᵥ k₁ *ᵥ x) = π.map v.κ *ᵥ ∑ σ ∈ b.s, b.J.map σ *ᵥ (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y σ) := by
      rw [v481252, v481252, w141667 b (k₁.map v.κ *ᵥ _), mulVec_sum, mulVec_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mulVec_sub, mulVec_sub, v347767 (π.map v.κ *ᵥ · = 0) (mulVec_zero _) (fun x y p q => by rw [mulVec_add, p, q, add_zero])
        (fun j a y m => (w042049 j y m).2 (not_not.2 a)) (w454697 (hom' b hε σ _) (w223984 σ)), sub_zero, mulVec_mulVec _ (b.J'.map σ), e,
        ← mulVec_mulVec]
    have := p2.v821038 (x := ∑ σ ∈ b.s, b.J.map σ *ᵥ (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y σ)) (fun j => by
      rw [Finset.sum_apply]
      exact v660036 _ (by positivity) fun σ _ => (w566889 v b.w910061.2.1 b.rat.2.2.1 σ).v821038 (y2 σ) (by positivity) (by positivity) j)
      w858269 (by positivity : (0 : ℝ) ≤ l ^ q.factorization l * (|r| * (l ^ q.factorization l * s)))
    rw [← E] at this
    exact (w106565.1 this j).trans_eq (by ring)) s0 lx
  refine ⟨k₁ *ᵥ x - π *ᵥ k₁ *ᵥ x, w800385 z (fun y => y - π *ᵥ y ∈ lo D₁.L h i) (by simp) (fun x y p q => by
      simpa only [mulVec_add, add_sub_add_comm] using add_mem p q) (fun j _ y m => ?_) _,
    w548899 (one_mul s ▸ w674330.v821038 lx one_pos.le s0) fun j => (A j).trans (mul_le_of_le_one_left s0 (inv_le_one_of_one_le₀ l1)), ?_⟩
  · have := w042049 j _ ((w097886 v.κ).2 m)
    rw [← v481252, ← v098781 v.κ] at this
    by_cases a : j ≤ i
    · rw [w296646 _ (this.2 (not_not.2 a)), sub_zero]; exact w535509 a m
    · rw [w296646 _ (this.1 a), sub_self]; exact zero_mem _
  · rwa [sub_sub_cancel, abs_of_nonneg (by positivity)]

theorem w155892 (hE : w745613) : w879276 := by
  intro c c₁
  obtain ⟨N, hN⟩ := w214379 c₁
  refine ⟨N + 2, fun C C' hC => ⟨0, fun D D' i q s τ q₁ κ l m k hk p0 k₁ g₁ e₁ => ?_⟩⟩
  obtain ⟨-, -, w188036, -, -, num, w265582⟩ := κ.on l m
  rw [w188036]
  generalize κ.d l m = d at w265582
  have hε := s.w451517.1.fa.2.2.1
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ κ.b hε).1 ℚ_[l] (τ.v l).κ
  have t : w873598 κ.b (τ.v l) d.e₁ := ⟨w265582.on.1, fun σ n => (w265582.off σ n).1⟩
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have w575353 := (τ.pl l m).2.2.2.1
  have ok : v364617 κ.D₁.L (τ.v l).toVal c₁ (l.1 ^ q₁.factorization l) := ⟨d.ok.1.1, by
    rw [← w323583 (τ.v l).κ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_natCast (τ.v l).κ, ← map_mul, (τ.v l).nm]
    exact d.ok.1.2⟩
  have e1 {y} (h : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, d.cut.2.2.1]
  have H (k) (hk : k ∈ w943703 D.L (w972854 l) (l.1 ^ (C * q₁.factorization l))⁻¹) (p0 : w320304 (τ.v l) k ∈ v132881 τ l) (k₁) (e : k₁ = (Φ ⟨k, hk.1⟩).1.1) :
      (w779333 (w972854 l) 1 k₁ ∧ w779333 (w972854 l) |((l.1 : ℝ) ^ (C * q₁.factorization l))⁻¹| (k₁ - 1)) ∧
      ∀ h ∈ [d.h, d.h'], w871030 κ.D₁.L (w972854 l) h ((l.1 : ℝ) ^ (τ.a l + C * q₁.factorization l))⁻¹ k₁ := by
    obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
    rw [← e] at a1 a2
    have w674330 : w779333 (w972854 l) 1 k₁ := a1 ▸ w506648 κ.b one_pos.le (w296541.1 hk).2.1.1
    refine ⟨⟨w674330, by rw [a1, w172349]; exact w506648 κ.b (abs_nonneg _) (w296541.1 hk).2.1.2⟩, fun h w005041 => ?_⟩
    have z : w873665 κ.D₁.L c₁ h := by
      rcases List.mem_pair.1 w005041 with rfl | rfl
      exacts [d.ty.1.w084346.1, d.ty.2]
    refine w216938 κ.b hε a2 w674330 (h₀ := τ.h) (fun σ => ?_) (w037980.1 p0.2).1.2 z (by positivity) (hN _ _ _ _ _ ok _ ((w899071 _).2 z)
      (w106565.2 (d.w236842.1 h (by rcases List.mem_pair.1 w005041 with rfl | rfl <;> simp)))) (lt_of_le_of_lt ?_ num)
    · rcases List.mem_pair.1 w005041 with rfl | rfl
      · exact (t.cases (e1 d.ty.1.mem.1) σ).imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, w265582.on.2.2.1 ▸ b⟩
      · by_cases n : w662836 (τ.v l) i.F σ
        · exact .inl (by rw [← t.on n, ← mulVec_mulVec, ← v481252, d.cut.2.2.2.2, v098781, mulVec_zero])
        · exact (w265582.off σ n).2.2.imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, b⟩
    · generalize q₁.factorization l = β
      rw [abs_of_pos w575353, show ((l.1 : ℝ) ^ β) ^ N * (l.1 ^ β * (τ.r l * l.1 ^ β)) * l.1 ^ (τ.a l + C * β) =
        τ.r l * l.1 ^ (τ.a l + (C + (N + 2)) * β) by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)) w575353.le
  obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
  have w568829 : k₁ = (Φ ⟨k, hk.1⟩).1 := Units.ext (e₁.trans a1.symm)
  obtain ⟨u1, w780697⟩ := H k hk p0 k₁.1 (by rw [w568829])
  obtain ⟨w247127, w187560⟩ := H k⁻¹ (inv_mem hk) (map_inv (w320304 (τ.v l)) k ▸ inv_mem p0) k₁⁻¹.1
    (by rw [w568829]; exact congrArg (·.1.1) (map_inv Φ ⟨k, hk.1⟩).symm)
  rw [← w568829] at a2
  obtain ⟨⟨⟨w076372, w855738⟩, pt⟩, -⟩ := p0
  replace w855738 := fun σ : w509195 => w163699.1 w855738 _ ⟨σ, rfl⟩
  replace pt := fun a m => w282474.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 pt a) m)
  have a3 : κ.b.J' * k₁.1.map (τ.v l).κ = (w320304 (τ.v l) k).1 * κ.b.J' := a2 (.refl ℂ)
  have c1 := (w306240.1 g₁).2 _ d.cut.1
  refine ⟨⟨⟨⟨w296541.2 ⟨g₁, u1, w247127⟩, w163699.2 ?_⟩, w282474.2 ?_⟩, w037980.2 ⟨⟨u1.1, w780697 _ (by simp)⟩, w247127.1, w187560 _ (by simp)⟩⟩,
    w037980.2 ⟨⟨u1.1, w780697 _ (by simp)⟩, w247127.1, w187560 _ (by simp)⟩⟩
  · rintro _ (rfl | rfl)
    · have := t.w618229 (A := d.e * k₁.1) (B := k₁.1 * d.e) (by
        rw [v817012, v817012, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w265582.on.2.1, a3, Matrix.mul_assoc, Matrix.mul_assoc, w265582.on.2.1, a3,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        exact congrArg (· * κ.b.J') (w855738 (.refl ℂ)))
      rwa [← mul_assoc, ← mul_assoc, c1, mul_assoc k₁.1, d.cut.2.2.1] at this
    · refine w506545 (τ.v l).κ (w469501 κ.b fun σ => ?_)
      have := w524466.1 ((s.w451517.1.ww.2.2.2.2.2.2.2 _ (w498036 (σ.symm : ℂ →+* ℂ) w076372)).1 (w524466.2 (w506545 σ (by
        rw [v817012, v817012]; exact (w489005 σ (w320304 (τ.v l) k).1).symm ▸ w855738 σ))) fun a m => w282474.2 (w296646 σ (by
        rw [v481252]; exact (w489005 σ (w320304 (τ.v l) k).1).symm ▸ pt _ (w210872 σ m))))
      replace this : s.w.1.map σ * k.1.map (τ.v l).κ = k.1.map (τ.v l).κ * s.w.1.map σ := by
        rw [← w489005 σ (k.1.map _), ← v817012, ← v817012]; exact congrArg (Matrix.map · σ) this
      rw [v817012, v817012, w106470, ← Matrix.mul_assoc, ← Matrix.mul_assoc, up κ.b κ.w080424.2.1, a2, Matrix.mul_assoc, Matrix.mul_assoc,
        up κ.b κ.w080424.2.1, a2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this]
  · have e2 : d.e₁ *ᵥ (d.x - d.e *ᵥ d.x) = d.x - d.e *ᵥ d.x := by rw [mulVec_sub, mulVec_mulVec, d.cut.2.2.1, d.cut.2.2.2.1]
    have w694113 : κ.b.J' *ᵥ ((τ.v l).κ ∘ (d.x - d.e *ᵥ d.x)) = τ.x - i.e *ᵥ τ.x := by
      rw [w920045, v481252, mulVec_sub, mulVec_mulVec, w265582.on.2.1, ← mulVec_mulVec, w265582.on.2.2.2]
    have := t.w291741 (x := k₁.1 *ᵥ (d.x - d.e *ᵥ d.x)) (y := d.x - d.e *ᵥ d.x) (by
      rw [v481252, mulVec_mulVec, a3, ← mulVec_mulVec, w694113]
      rcases τ.w504903.mem.2.2.2.2 with h | h
      · exact pt _ (h ▸ s.w451517.1.mu.2.2.2.2.1)
      · rw [h, sub_self, mulVec_zero])
    rwa [mulVec_mulVec, c1, ← mulVec_mulVec, e2] at this
end w581521.w608183.w421579

import P.M53216
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w421579
open Matrix Polynomial
open L (w954675)
open E (w870640)
open w926680 (w871141)
section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K] (v : Val K)
variable {L v} {g : GL (Fin n) K} {h : w295602 n K} {r : ℝ}
end
variable {D D₁ : w063846} {F : w870640} {ε : w427199 D.n ℂ} {q : ℕ} (b : w708367 D D₁ F ε q)
section
variable {K : Type} [Field K] {v : Val K}
end
variable {l : ℕ} [Fact l.Prime] {v : v921748 l}
theorem w786613 [w399838.T.Sc] (w454723 : T.w681509) (hE : w745613) : w581521.w608183.T.w879276 := by
  intro c c₁
  obtain ⟨N, hN⟩ := w454723 c₁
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

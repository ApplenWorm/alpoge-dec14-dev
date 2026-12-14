import P.M34877
import P.M05870
import P.M97952

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w837530.E
open Matrix Complex w581521 w581521.L w175273 w399838.K w399838.w060607 w175273.w675311
open w175273.S hiding w946320 w704041 w172778
open w399838 (A w123946 w265480 w733626)
variable {s : Sc} {n m : ℕ} {D : w194980 n} {L' : w148367 m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} {y : w295602 n ℝ}

theorem w257816 (a : v393366 D L' α β) (h : v229830 D y) {d : w295602 n ℚ} (d0 : d ∈ G D ℚ 0) (q : α *ᵥ d = 0)
    (k : (v132881 D ℚ - β * α)ᵀ *ᵥ w825663 D.L ℚ *ᵥ d = 0) : d = 0 := by
  have c : ∀ z ∈ G D ℚ 0, α *ᵥ z = 0 → v508012 ℝ z ⬝ᵥ w825663 D.L ℝ *ᵥ v508012 ℝ d = 0 := fun z p q => by
    have := congrArg (dotProduct z) k
    rw [dotProduct_mulVec, vecMul_transpose, sub_mulVec, ← mulVec_mulVec, q, (w899749 p).1, mulVec_zero, sub_zero] at this
    rw [← w787352, w358567]
    simpa [dotProduct, w175273.v508012] using congrArg (Rat.cast : ℚ → ℝ) this
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun (a.w684624 (d := v508012 ℝ d) h (w498036 (Rat.castHom ℝ) d0)
    ((w358567 α d).trans (funext fun i => by simp [q])) (c D.w (w579066 (R := ℚ)) (a.w661122 (R := ℚ))) (c d d0 q)) i)
theorem w972349 [u : w812906 s D.L 0] [w779472 ℚ s D.w 0] [w219439 s m 0] [w779472 ℚ s α 0] [w779472 ℚ s β 20] (a : v393366 D L' α β) (h : v229830 D y) :
    ∃ β', w779472 ℚ s β' 50 ∧ v393366 D L' α β' ∧ ∀ x z, ad D.L ℚ (β' *ᵥ x) *ᵥ β' *ᵥ z = β' *ᵥ ad L' ℚ x *ᵥ z := by
  have := u.dim
  have w684624 := @w257816 _ _ _ _ _ _ _ a h
  have w087246 : α * (v132881 D ℚ - β * α) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, a.inv, Matrix.one_mul]; exact sub_eq_zero.2 (a.w551844 (R := ℚ))
  have w105579 : v132881 D ℚ * (v132881 D ℚ - β * α) = v132881 D ℚ - β * α := by rw [mul_sub, ← Matrix.mul_assoc, a.w277002, w607316]
  have w358612 : (v132881 D ℚ - β * α)ᵀ * (v132881 D ℚ - β * α)ᵀ = (v132881 D ℚ - β * α)ᵀ := by
    rw [← transpose_mul, sub_mul, w105579, Matrix.mul_assoc, w087246, Matrix.mul_zero, sub_zero]
  have : w779472 ℚ s (v132881 D ℚ - β * α) 24 := ⟨v015092 s _⟩
  generalize v132881 D ℚ - β * α = Q at *
  have q0 : ∀ v, Q *ᵥ v ∈ G D ℚ 0 ∧ α *ᵥ Q *ᵥ v = 0 := fun v =>
    ⟨by rw [← w105579, ← mulVec_mulVec]; exact v674970 _, by rw [mulVec_mulVec, w087246, zero_mulVec]⟩
  obtain ⟨N, _, w862949, d⟩ : ∃ N, w779472 ℚ s N 30 ∧ Qᵀ * w825663 D.L ℚ * Q = Qᵀ * N ∧ ∀ v, Q *ᵥ v = 0 → v ⬝ᵥ N *ᵥ v = v ⬝ᵥ v :=
    ⟨Qᵀ * w825663 D.L ℚ * Q + (1 - Qᵀ), ⟨v015092 s _⟩, by linear_combination (norm := noncomm_ring) w358612 * (1 - w825663 D.L ℚ * Q), fun v e => by
      simp [add_mulVec, sub_mulVec, ← mulVec_mulVec, e, dotProduct_mulVec v Qᵀ, vecMul_transpose]⟩
  replace d : N * N⁻¹ = 1 := mul_nonsing_inv _ (Ne.isUnit fun e => by
    obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 e
    refine v0 (dotProduct_self_eq_zero.1 ((d v (w684624 (q0 v).1 (q0 v).2 ?_)).symm.trans (by rw [e, dotProduct_zero])))
    rw [mulVec_mulVec, mulVec_mulVec, w862949, ← mulVec_mulVec, e, mulVec_zero])
  have a' : v393366 D L' α ((1 - Q * N⁻¹ * Qᵀ * w825663 D.L ℚ) * β) := ⟨by simp [← Matrix.mul_assoc, Matrix.mul_sub, w087246, a.inv],
    by simp [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, w105579, a.w277002], a.ker, a.hom⟩
  refine ⟨_, ⟨v015092 s _⟩, a', fun x z => sub_eq_zero.1 (w684624 (sub_mem (w361513 (j := 0) (k := 0) (a'.w429588 x) (a'.w429588 z)) (a'.w429588 _)) ?_ ?_)⟩
  · rw [← w108989 α, ← w108989 (_ * β), mulVec_sub, a'.w198630, a'.w676887, a'.w676887, a'.w676887, sub_self]
  rw [mulVec_sub, mulVec_sub, sub_eq_zero]
  refine .trans (dotProduct_eq _ 0 fun v => ?_) ?_
  · rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, ← neg_inj, ← w519622, w605519, ← w108989 (_ * β),
      (a.w708359 (q0 v).1).1 (q0 v).2 _ (a'.w429588 x)]
    simp
  · rw [← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, show Qᵀ * w825663 D.L ℚ * (1 - Q * N⁻¹ * Qᵀ * w825663 D.L ℚ) = 0 by
      linear_combination (norm := noncomm_ring) -(w862949 * N⁻¹ + Qᵀ * d) * Qᵀ * w825663 D.L ℚ - w358612 * w825663 D.L ℚ, zero_mulVec]

theorem w511153 (x : w481439) {F : ℕ → ℕ} (γ : w265480 F) : w696546 (w733626 F) := by
  intro n D μ₀ h₀ g r B 𝔲 e f R ⟨w942729, w733344, ⟨sd, _⟩, c1, c2, _⟩
  obtain ⟨y₀, v, t, h, w573381, ht, rfl⟩ := id h₀
  obtain ⟨s, b, l⟩ : ∃ s : Sc, s.R = R ∧ s.v836415 60 ≤ w733626 F R := ⟨w975141 sd.1, rfl, w349825 γ (by omega) R⟩
  subst b
  obtain ⟨u, _⟩ := v276258 (s := s) w942729 le_rfl
  have := u.dim
  have : w219439 s B.D.n 0 := ⟨sd.2.1.1⟩
  have : w779472 ℚ s e.α 0 := w536605 c1
  have : ∀ i, w779472 ℚ s (v180813 e (Pi.single i 1)) 0 := fun i => w536605 fun _ _ => c2 i _ _
  have w915672 : ∀ z, w779472 ℚ s z 56 → ∀ i j, w399838.w384056 (w733626 F s.R) (v180813 e z i j) := fun z _ i j => by
    have := w448817 v783589.w085240 (w758391 (v599770 s 60 (q := (∑ k, z k • v180813 e (Pi.single k 1)) i j)) l)
    simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ'] at this
    exact ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le this.2), this.1⟩
  have : w779472 ℚ s (e.α * e.αᵀ) 2 := ⟨v015092 s _⟩
  have : w779472 ℚ s (v132881 D ℚ * (e.αᵀ * (e.α * e.αᵀ)⁻¹)) 20 := ⟨v015092 s _⟩
  obtain ⟨β, _, a, hm⟩ := w972349 (s := s) (L' := B.D.L) (α := e.α) (β := v132881 D ℚ * (e.αᵀ * (e.α * e.αᵀ)⁻¹)) ⟨by
    obtain ⟨c, hc⟩ := v762676 e
    rw [← Matrix.mul_assoc, v604374 fun _ => (w858388 e).2, ← Matrix.mul_assoc]
    exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (PosDef.mul_conjTranspose_self _ fun p q o => by
      simpa [hc] using congrArg (· ᵥ* c) o).isUnit), by rw [← Matrix.mul_assoc, w607316], fun _ => w858388 e, fun z => (e.w059037 z).2.1⟩ h
  have k : ∀ y ∈ w686899 D y₀, w539019 D y v t ∈ v202846 D (w539019 D y₀ v t) ∧ (e.σ (w539019 D y v t)).2 = w246276 ℝ e.α *ᵥ y := fun y q => by
    have m := (w176196 h w573381 ht).2 ⟨y, q, v, w573381, t, ht, rfl⟩
    refine ⟨m, funext fun i => ofReal_injective (congrFun ((w023841 e m).2.1.trans (?_ : _ = v337716 _)) i)⟩
    rw [mulVec_smul, ← a.w551844 (R := ℂ), ← mulVec_mulVec, (w175670 (w686899.v451400 q) w573381 ht).1, mulVec_sub, mulVec_smul, mulVec_smul, a.w661122, w801708,
      ← w310194 ofRealHom]
    rw [smul_zero, sub_zero, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]; rfl
  obtain ⟨m, o'⟩ := k y₀ (mem_connectedComponentIn h)
  obtain ⟨y, q, o, -⟩ := a.w069986 h ((connectedComponentIn_eq (o' ▸ (w023841 e m).1.2)).le (mem_connectedComponentIn B.D.mem))
  obtain ⟨μ, m, o⟩ : ∃ μ ∈ v202846 D (w539019 D y₀ v t), (e.σ μ).2 = B.D.y₀ := ⟨_, (k y q).1, (k y q).2.trans o⟩
  have w059037 := fun p q => (w293559 e x h₀ p q).1.symm
  have w942729 : ∀ {k} (M : Matrix (Fin n) (Fin k) ℚ) (c : w295602 k ℚ), ∑ i, c i • v180813 e (M *ᵥ Pi.single i 1) = v180813 e (M *ᵥ c) := fun M c => by
    simp only [← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ']
  have z0 : ∀ p, (v132881 D ℚ - β * e.α) *ᵥ p ∈ G D ℚ 0 := fun p => by
    rw [sub_mulVec, ← mulVec_mulVec]; exact sub_mem (v674970 p) (a.w429588 _)
  have w617143 : ∀ p, ∀ q ∈ G D ℚ 0, v180813 e ((v132881 D ℚ - β * e.α) *ᵥ p) * v180813 e q = v180813 e q * v180813 e ((v132881 D ℚ - β * e.α) *ᵥ p) := fun p q o => by
    rw [← sub_eq_zero, w059037, e.inj.2.2.2 _ (z0 p) (by
      rw [sub_mulVec, mulVec_sub, w121116, mulVec_mulVec, ← Matrix.mul_assoc, a.inv, Matrix.one_mul, sub_self]) q o, map_zero]
  refine ⟨n, ⟨fun i => v180813 e (β *ᵥ Pi.single i 1), fun i => v180813 e ((v132881 D ℚ - β * e.α) *ᵥ Pi.single i 1), w917840 μ, w228282.v918804 (e.σ μ).1,
    Fintype.linearIndependent_iff.2 fun c o => congrFun (?_ : c = 0), fun i j => ?_, fun _ => (w479829 e x _).2.1, fun _ => (w479829 e x _).2.1,
    fun _ => ⟨fun _ => w617143 _ _ (a.w429588 _), fun _ => w617143 _ _ (z0 _)⟩, (w023841 e m).1.1.2, (((x.G.f.w079153 g).1 _ (w023841 e m).1.1.2).2.2.2.2 _).2 (w577332 fun φ => ?_)⟩,
    (le_of_add_le_left w733344).trans ((s.up (i := 0)).trans l), (o097893 s _ _).trans l, fun i => w915672 _ ⟨v015092 s _⟩, fun i => w915672 _ ⟨v015092 s _⟩⟩
  · rw [w942729] at o
    have := congrArg (e.α *ᵥ ·) (f (β *ᵥ c - w731930 D ℚ (β *ᵥ c) • D.w) (sub_mem (S := Submodule ℚ _) (a.w429588 c) ((G D ℚ 0).smul_mem _ w579066)) ?_)
    · simpa [mulVec_sub, mulVec_smul, w661122 e, a.inv] using this
    rintro p (q | q) <;> rw [w550753, w758509, sub_mulVec, smul_mulVec, show ad D.L ℚ D.w *ᵥ p = _ from q]
    · have i : _ ∈ G D ℚ 1 := sub_mem (w361513 (j := 0) (k := 1) (a.w429588 c) q) ((G D ℚ 1).smul_mem (w731930 D ℚ (β *ᵥ c)) q)
      rw [Nat.cast_one, one_smul]
      refine e.inj.2.1 _ ((v321794 e x i).trans ?_) (w550448 e i)
      rw [w108989, ← w691979 e x h₀ _ (w452417 q).1, o]
      simpa using (w658901 x 0 0 0 0 0).symm
    · rw [w454538 (w851052 h) _ q, smul_smul, mul_comm, Nat.cast_ofNat, sub_self]
  · rw [w059037, hm, ← w942729]
    simp [ad, Pi.single_apply]
  · have p : ∀ {k} (c : w295602 k ℝ) (M : Fin k → w810138.v460876 g ℚ), (∑ i, c i • w246276 ℝ (M i)).map φ = ∑ i, (φ ∘ c) i • M i := fun c M =>
      (map_sum φ.mapMatrix _ _).trans (Finset.sum_congr rfl fun i _ => w000817 φ _ _)
    refine .trans ?_ (w137435 (e := e) x m φ).symm
    rw [Matrix.map_add _ φ.map_add, Finset.smul_sum]
    simp only [smul_smul]
    refine (congrArg₂ _ (p ((2 : ℝ) • B.D.y₀) _) (p _ _)).trans ?_
    rw [w942729, w942729, ← o, ← w639108 e m, w783970, ← map_add, sub_mulVec, mulVec_mulVec, add_sub_cancel, (w462872 e x _).1]
end w837530.E

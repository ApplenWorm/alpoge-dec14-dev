import P.M82290
import P.M91269

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem w774806 {x : Matrix ι ι ℚ} (h : ∀ (l : ℕ) [Fact l.Prime], w342685 ℚ_[l] x ∈ w635444 l) : w914793 x := fun i j => by
  refine ⟨(x i j).num, Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l p d => ?_)⟩
  have := Fact.mk p
  exact (PadicInt.norm_natCast_lt_one_iff.2 d).ne (PadicInt.isUnit_iff.1 (PadicInt.isUnit_den _ (h l i j)))
section
variable {l : ℕ} [Fact l.Prime]
theorem w700698 {a : ℕ} (h : ¬l ∣ a) : (a : ℚ_[l])⁻¹ ∈ PadicInt.subring l := by
  rw [PadicInt.mem_subring_iff, norm_inv, Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h), inv_one]
theorem w330865 {c : ℚ_[l]} (h : c ∈ PadicInt.subring l) (a : ℕ) : ∃ (t : ℤ), ∃ z ∈ PadicInt.subring l, c = t + l ^ a * z := by
  obtain ⟨x, rfl⟩ : ∃ x : ℤ_[l], (x : ℚ_[l]) = c := ⟨⟨c, h⟩, rfl⟩
  obtain ⟨n, z, e⟩ : ∃ (n : ℕ) (z : ℤ_[l]), z * (l : ℤ_[l]) ^ a = x - n :=
    ⟨_, Ideal.mem_span_singleton'.1 (PadicInt.appr_spec a x)⟩
  have : (z : ℚ_[l]) * l ^ a = x - n := by exact_mod_cast congrArg (fun y : ℤ_[l] => (y : ℚ_[l])) e
  exact ⟨n, z, z.2, by rw [Int.cast_natCast]; linear_combination -this⟩
theorem w737769 {f : ℕ → ℤ} (h : ∀ k, ((l ^ k : ℕ) : ℤ) ∣ f k) : Tendsto (fun k => (f k : ℚ_[l])) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun k => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (l : ℚ_[l])) Padic.norm_p_lt_one)
  obtain ⟨c, e⟩ := h k
  rw [e]; push_cast; rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one c)
abbrev w276667 (l : ℕ) [Fact l.Prime] : Matrix ι ι ℤ →+* Matrix ι ι ℚ_[l] := (Int.castRingHom ℚ_[l]).mapMatrix
theorem w269026 (A : Matrix ι ι ℤ) : w342685 ℚ_[l] (w622489 A) = w276667 l A := by ext; simp [w622489]
theorem v999886 {A B : ℕ → Matrix ι ι ℤ} {X Y : Matrix ι ι ℚ_[l]} (a : Tendsto (fun k => w276667 l (A k)) atTop (𝓝 X))
    (b : Tendsto (fun k => w276667 l (B k)) atTop (𝓝 Y)) (h : ∀ k i j, ((l ^ k : ℕ) : ℤ) ∣ (A k - B k) i j) : X = Y :=
  sub_eq_zero.1 (tendsto_nhds_unique (a.sub b) (by
    simp only [← map_sub]; exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => w737769 fun k => h k i j))
variable (l) in
theorem w554129 {u : ℕ → Matrix ι ι ℤ} (h : ∀ N N' : ℕ, 0 < N' → N ∣ N' → ∀ i j, (N : ℤ) ∣ (u N - u N') i j) :
    ∃ V ∈ w635444 l, ∀ d, 0 < d → Tendsto (fun k => w276667 l (u (d * l ^ k))) atTop (𝓝 V) := by
  have p : ∀ k, 0 < l ^ k := fun k => pow_pos (Fact.out : l.Prime).pos k
  have : ∀ i j, ∃ c, Tendsto (fun k => (u (l ^ k) i j : ℚ_[l])) atTop (𝓝 c) := fun i j =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ 1 (Padic.norm_p_lt_one (p := l)) fun k => by
      obtain ⟨c, e⟩ := h _ _ (p (k + 1)) (pow_dvd_pow l k.le_succ) i j
      rw [dist_eq_norm, ← Int.cast_sub, ← Matrix.sub_apply, e]; push_cast; rw [norm_mul, norm_pow, one_mul]
      exact mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one c))
  choose V hV using this
  refine ⟨Matrix.of V, fun i j => le_of_tendsto' (hV i j).norm fun k => Padic.norm_int_le_one _, fun d d0 =>
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_⟩
  simpa using (hV i j).sub (w737769 fun k => h _ _ (mul_pos d0 (p k)) (Dvd.intro_left d rfl) i j)
end
theorem w980120 {K : Type} [Field K] {Γ : Subring K} {x : Matrix ι ι K} (h : x ∈ Γ.matrix) {w : ι → K} (k : ∀ i, w i ∈ Γ) (i : ι) :
    (x *ᵥ w) i ∈ Γ := Γ.sum_mem fun j _ => Γ.mul_mem (h i j) (k j)
theorem w022620 (𝓜 : ∀ (l : ℕ) [Fact l.Prime], Submonoid (Matrix ι ι ℚ_[l])) {N : ℕ} (w314287 : 0 < N)
    (h : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ 𝓜 l, (N : ℚ_[l]) • x ∈ w635444 l) : ∃ B B' : Matrix ι ι ℚ, w914793 B ∧ B * B' = 1 ∧
      ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ 𝓜 l, w342685 ℚ_[l] B' * x * w342685 ℚ_[l] B ∈ w635444 l := by
  have w942729 : ∀ (l : ℕ) [Fact l.Prime] (c : ℤ) (v : ι → ℤ), (fun j => ((c • v) j : ℚ_[l])) = (c : ℚ_[l]) • fun j => (v j : ℚ_[l]) :=
    fun l _ c v => by ext; simp
  let L : Submodule ℤ (ι → ℤ) :=
    { carrier := {v | ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ 𝓜 l, ∀ i, (x *ᵥ fun j => (v j : ℚ_[l])) i ∈ PadicInt.subring l}
      zero_mem' := fun l _ x _ i => by simp [mulVec, dotProduct]
      add_mem' := fun a b l _ x m i => by
        convert add_mem (a l x m i) (b l x m i) using 1; simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      smul_mem' := fun c v a l _ x m i => by rw [w942729, mulVec_smul]; exact mul_mem (intCast_mem _ c) (a l x m i) }
  have sc : ∀ (l : ℕ) [Fact l.Prime] (x : Matrix ι ι ℚ_[l]) (c : ℕ) (v : ι → ℤ), (c : ℚ_[l]) • x ∈ w635444 l →
      ∀ i, (x *ᵥ fun j => ((c • v) j : ℚ_[l])) i ∈ PadicInt.subring l := fun l _ x c v m i => by
    rw [← natCast_zsmul, w942729, mulVec_smul, ← smul_mulVec, Int.cast_natCast]; exact w980120 m (fun j => intCast_mem _ _) i
  obtain ⟨n, B, C, a, b, m⟩ := w502884 L N fun v l _ x k => sc l x N v (h l x k)
  obtain ⟨e⟩ : Nonempty (ι ≃ Fin n) := ⟨Fintype.equivFinOfCardEq (by
    have := trace_mul_comm B C
    rw [a, b, trace_smul, trace_smul, trace_one, trace_one] at this; simpa [w314287.ne'] using this)⟩
  obtain ⟨B, C, a, m⟩ : ∃ B C : Matrix ι ι ℤ, B * C = N • 1 ∧ ∀ x, x ∈ L ↔ ∃ y, B *ᵥ y = x :=
    ⟨B.submatrix id e, C.submatrix e id, by rw [submatrix_mul_equiv, a]; rfl, fun x => (m x).trans
      ⟨fun ⟨y, k⟩ => ⟨y ∘ e, by rw [submatrix_mulVec_equiv, ← k]; simp [Function.comp_def]⟩,
        fun ⟨y, k⟩ => ⟨y ∘ e.symm, by rw [← k, submatrix_mulVec_equiv]; rfl⟩⟩⟩
  have w966260 : (N : ℚ) ≠ 0 := by exact_mod_cast w314287.ne'
  have w674330 : w622489 B * (N : ℚ)⁻¹ • w622489 C = 1 := by rw [Matrix.mul_smul, ← w865032, a, w331641, w005516, inv_smul_smul₀ w966260]
  refine ⟨w622489 B, _, w108499 _, w674330, fun l _ x k i j => ?_⟩
  obtain ⟨s, N', n1, w570428⟩ := Nat.exists_eq_pow_mul_and_not_dvd w314287.ne' l (Fact.out : l.Prime).ne_one
  have c := (m _).2 ⟨Pi.single j 1, rfl⟩ l
  rw [mul_assoc, w269026]
  change (_ *ᵥ x *ᵥ fun r => (B r j : ℚ_[l])) i ∈ _
  simp only [mulVec_single_one, col_apply] at c
  generalize (fun r => (B r j : ℚ_[l])) = v at c
  choose t z w617143 w020316 using fun i => w330865 (mul_mem (w700698 n1) (c x k i)) s
  have w : x *ᵥ v = (fun j => ((N' • t) j : ℚ_[l])) + (N : ℚ_[l]) • z := funext fun i => by
    have : (N' : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 fun o => n1 (o ▸ dvd_zero l)
    rw [(inv_mul_eq_iff_eq_mul₀ this).1 (w020316 i), w570428]; simp; ring
  obtain ⟨y, hy⟩ := (m (N' • t)).1 fun l' _ x' k' => by
    by_cases o : l' = l
    · subst o
      intro i
      rw [← sub_eq_iff_eq_add.2 w, mulVec_sub, mulVec_mulVec, mulVec_smul, ← smul_mulVec]
      exact sub_mem (c _ (mul_mem k' k) i) (w980120 (h _ x' k') w617143 i)
    · refine sc l' x' N' t ?_
      have := w451333 (w700698 (a := l ^ s) fun d => o ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1
        ((Fact.out : l'.Prime).dvd_of_dvd_pow d))) (h l' x' k')
      rwa [w570428, Nat.cast_mul, mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero s (Fact.out : l.Prime).ne_zero))] at this
  rw [w, ← hy, show (fun j => ((B *ᵥ y) j : ℚ_[l])) = w276667 l B *ᵥ fun j => (y j : ℚ_[l]) from
    funext ((Int.castRingHom ℚ_[l]).map_mulVec B y), mulVec_add, mulVec_mulVec, ← w269026, ← map_mul, mul_eq_one_comm.1 w674330, map_one,
    one_mulVec, mulVec_smul, ← smul_mulVec, ← Rat.cast_natCast, ← w556455, smul_inv_smul₀ w966260]
  exact (PadicInt.subring l).add_mem (intCast_mem _ (y i))
    (w980120 (Γ := PadicInt.subring l) (x := w342685 ℚ_[l] (w622489 C)) (fun r t => (w108499 C).v509008 _ r t) w617143 i)

end w581521.w418758

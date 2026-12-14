import P.M68268
import P.M73971
import P.M88298
import P.M22267

section

open w403962 w403962.w864268 w403962.v227629 w403962.w732699
namespace w595962

open Matrix Module

theorem w232854 {G : Type} [AddCommGroup G] {a b : ℕ} (h : a.Coprime b) {x : G}
    (ha : a • x = 0)
    (hb : b • x = 0) : x = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h
    (addOrderOf_dvd_of_nsmul_eq_zero ha)
    (addOrderOf_dvd_of_nsmul_eq_zero hb))

theorem w472312 {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q,
    n • Q = P)
    (f : AddMonoid.End G) (four : ∀ P, 4 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 2 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 2 ^ j • P = 0) :
      f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 4 * S := by
    choose q hq using div 4 four_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := four (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 4 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  obtain ⟨v, w573381⟩ := w552837.w834055 (R := AddMonoid.End G) k₀
  obtain ⟨U, hU⟩ := w573381 S
  obtain ⟨Q, rfl⟩ := div (2 ^ v) (by positivity) P
  have q := DFunLike.congr_fun (hU ▸ geom_sum_mul (1 + 4 * S) k) Q
  generalize 1 + 4 * S = f at *
  replace q : 2 ^ v • (f Q - Q + 2 • U (f Q - Q)) = 0 :=
    q.trans (sub_eq_zero.2 (h (j + v) Q (by rw [pow_add, mul_smul, o])))
  rw [smul_add, smul_comm, ← map_nsmul U, smul_sub, ← map_nsmul] at q
  have z : 2 ^ j • (f (2 ^ v • Q) - 2 ^ v • Q) = 0 := by
    rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  rw [← sub_eq_zero]
  generalize f (2 ^ v • Q) - 2 ^ v • Q = D at q z
  clear o
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r ?_
    rw [eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z, map_zero,
      neg_zero]

theorem w793211 (γ : RingAut w456366) (Z : Finset w456366) :
    ∃ k ≠ 0, ∀ z ∈ Z, (γ ^ k) z = z := by
  choose k k₀ h using fun z : w456366 => show ∃ k ≠ 0, γ ^ k • z = z by
    have i := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z |>.isIntegral
    obtain ⟨a, b, l, e⟩ :=
      Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => γ ^ n • z) (fun n =>
      Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero i,
        (Polynomial.aeval_algHom_apply (γ ^ n).toRingHom.toRatAlgHom z
        _).trans (by rw [minpoly.aeval, map_zero])⟩) ((minpoly ℚ z).rootSet_finite w456366)
    exact ⟨b - a, by omega, smul_left_cancel (γ ^ a) (by
      rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' l.le, e])⟩
  refine ⟨∏ z ∈ Z, k z, Finset.prod_ne_zero_iff.2 fun z _ => k₀ z, fun z m => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem k m
  rw [e, pow_mul]
  exact pow_mem (MulAction.mem_stabilizer_iff.2 (h z)) c

variable {K L M : w982096} [NumberField K] [NumberField L] [NumberField M] {A : w667230 K}
    {e : w456366 →+* ℂ} {ε : ℚ → w456366}
  {g p : ℕ} {X : w366926 M e ε (Fin g)} {π : w882018 (Fin g) →+ w316265 A}
    [Fact p.Prime] {ι : w456366 →+* PadicAlgCl p}

omit [NumberField K] in
theorem w581231 {γ : w558530 K} {l : ℕ} (l₀ : l ≠ 0)
    (h : ∀ (N : ℕ) (P : w316265 A), ¬ p ∣ N → N • P = 0 → l • (γ • P - P) = 0) (N : ℕ)
      (P : w316265 A) (n : ¬ p ∣ N)
    (o : N • P = 0) : γ • P = P := by
  have pp : p.Prime := Fact.out
  obtain ⟨s, l, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd l₀ p pp.ne_one
  obtain ⟨Q, rfl⟩ : ∃ Q, l • Q = P :=
    (w600479 K A l (right_ne_zero_of_mul l₀)).1 P
  refine sub_eq_zero.1 (w232854 ((pp.coprime_iff_not_dvd.2 n).pow_left s) ?_ ?_)
  · rw [smul_comm γ, ← smul_sub, ← mul_smul]
    exact h (N * l) Q (fun r => (pp.dvd_mul.1 r).elim n q) (by rw [mul_smul, o])
  · rw [smul_sub, smul_comm, o, smul_zero, sub_zero]

theorem w487763 {ι : Type} [Fintype ι] {n l : ℕ} {W φ} (z : w552837.w943462
    (n := Fin n) (ι := ι) X π W φ l) (le : K ≤ L)
    (f : ∀ γ : w558530 L, w552837.w895582 ε π φ (v243971 le γ)) :
      ∃ Y : w366926 L e ε (Fin n), ∀ γ : w558530 L,
      ((∀ (j : ℕ) (P : w316265 A), 2 ^ j • P = 0 → v243971 le γ • P = P) → ∀ j,
        w913578 Y.Φ γ (2 ^ j)) ∧
        ∀ a : w882018 (Fin n), ∃ a' : w882018 (Fin n), Y.Φ γ a = a' ∧ ∀ i,
          v243971 le γ • π (φ i a) = π (φ i a') := by
  classical
  obtain ⟨c, θ, w457948, law⟩ := z.w451279
  let w : w558530 L →* AddMonoid.End (w316265 A) :=
    (DistribMulAction.toAddMonoidEnd (w558530 K) (w316265 A)).comp (v243971 le)
  let ρ : ι → w882018 (Fin n) →+ w316265 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, w314287, hN⟩ := w123647 a
    obtain ⟨U, -, u⟩ := law _ (f γ) N w314287
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ w429632 (Fin n) := z.low
  have up : ∀ a ∈ w429632 (Fin n), ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ :=
    w552837.w576684 w ρ (w429632 (Fin n)) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, w269440⟩ := w137061 (r := 2) l z.iso.ne
  have fx : ∀ γ : w558530 L, (∀ (j : ℕ) (P : w316265 A), 2 ^ j • P = 0 →
    v243971 le γ • P = P) →
      ∀ j, w913578 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (w552837.w264317 (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := w269440
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have w691979 : w822855 ε θ Φ := by
    refine w786649 w457948 ⟨fun γ N w314287 => ?_, fun N w314287 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N w314287
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : v892385 (Fin n) N × ι =>
        w865296 (ρ x.2 (w560311 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := w559830 w314287 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (v243971 le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.w774495.w460716.imp fun m hm γ i => fx γ (hm _ i)
  exact ⟨⟨θ, Φ, W, c, w691979, w457948⟩, fun γ => ⟨fx γ, fun a => (t γ a).imp fun _ h => ⟨hΦ γ _ _ h, h⟩⟩⟩

theorem w192507 (b : w552837.w054684 A X π) (t : p ≠ 2)
    (h : ∀ γ : w558530 K, w171965 ι 1 γ.1 → ∀ (j : ℕ) (P : w316265 A),
      2 ^ j • P = 0 → γ • P = P) {γ : w558530 K}
    (f : w171965 ι 1 γ.1) : ∀ (N : ℕ) (P : w316265 A), ¬ p ∣ N → N • P = 0 →
      γ • P = P := by
  obtain ⟨W, φ, l, -, -, z, z₁, -⟩ :=
    w552837.w715895 (n := Fin (8 * g)) b (Fintype.equivOfCardEq (by simp))
  have w313712 : ε (1 / 8) ^ 2 ^ 4 = 1 := e.injective (by
    rw [map_pow, X.w457948.ex, map_one, w244397, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, -, w816915⟩ := w814108.w512005 (K := K) (by norm_num) w313712
  have fin := w693972 w600479 A (by
    norm_num : 8 ≠ 0)
  obtain ⟨K₂, _, le₂, -, w660804⟩ := w814108.w235671
    ((DistribMulAction.toAddMonoidEnd (w558530 K) (w316265 A)).comp (v243971 le₁))
      fin le_rfl
    ((w309365 fin).imp fun S k γ => k (v243971 le₁ γ))
  obtain ⟨Y, hY⟩ := w487763 z (le₁.trans le₂) fun γ =>
    z₁ _ ⟨(w660804 (v243971 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  let E : w922753 (w877358.w980628 (ι.comp (algebraMap K w456366))) :=
    ⟨p, ι, fun _ => Iff.rfl⟩
  have h₁ := w816915 γ (w040510 E (fun d =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
    (Nat.Prime.dvd_of_dvd_pow Fact.out (Int.natCast_dvd_natCast.1 ((E.w522751 _).1 d))))) f
      w313712)
  have h₂ := (w660804 ⟨γ.1, h₁⟩).2 (h γ f 3)
  have u (τ : w558530 K₂) (i : w171965 ι 1 τ.1) :=
    (hY τ).1 (h (v243971 (le₁.trans le₂) τ) i)
  refine w581231 z.iso.ne fun N P n o => ?_
  obtain ⟨a, rfl⟩ :=
    b.w069986 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, Nat.pos_of_ne_zero fun c =>
    n (c ▸ dvd_zero _), o⟩)
  obtain ⟨x, hx⟩ := z.w069986 fun _ => a
  obtain ⟨y, y₁, y₂⟩ := (hY ⟨γ.1, h₂⟩).2 x
  have := z.up _ (QuotientAddGroup.eq_iff_sub_mem.1 (y₁.symm.trans (w462288 Y t (by
    decide) dvd_rfl
    (w444672 Y t (by decide) dvd_rfl u)
    (τ := ⟨γ.1, h₂⟩) f (u ⟨γ.1, h₂⟩ f 5) n x ((QuotientAddGroup.eq_zero_iff (N • x)).2
      (z.low _ fun i => by rw [map_nsmul, map_nsmul, hx, o]))))) 0
  rw [map_nsmul, map_sub, map_sub, ← y₂, hx] at this
  exact this

theorem w597144 (b : w552837.w054684 A X π) (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0)
    (w763354 : 8 ∣ r) :
    (∀ γ : w558530 K, w171965 ι 1 γ.1 → ∀ (N : ℕ) (P : w316265 A), ¬ p ∣ N →
      N • P = 0 → γ • P = P) ↔
      (∀ γ : w558530 K, w171965 ι 1 γ.1 → ∀ P : w316265 A, 4 • P = 0 →
        γ • P = P) ∧
        w418408.w057728 ι fun c : v892385 (Fin g) r => X.θ (w560311 c) := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 2 ^ j :=
    fun d => t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 2),
    w444672 X t r₀ w763354 fun τ f j y o => ?_⟩,
    fun ⟨four, u⟩ _ => w192507 b t fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (w232854 ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.w670872 τ (v243971 b.le τ) rfl (p ^ s • a) (p ^ s • a) (h (v243971 b.le τ) f
        (m * 2 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (2 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.w691979.cont 32 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := w793211 γ.1 (S ∪ Finset.univ.image fun i => (β i : w456366))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z :=
    fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : w171965 ι 1 (γ ^ k).1 := by
    simpa only [one_pow] using w418408.w203729 f k
  refine w472312 (fun n z => (w600479 K A n z).1)
    (DistribMulAction.toAddMonoidEnd _ _ γ) (four γ f) k₀
    fun j P o => ?_
  rw [← map_pow]
  refine w581231 m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ :=
    b.w069986 (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by
      rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.w069986 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1
    ((b.w670872 ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (w462288 X t r₀ w763354 u (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by
      simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end w595962

end

section

open w403962.w864268 w403962.w393261 w403962.v227629 w403962.w732699
namespace w595962

open Matrix

theorem w906315 {I : Type} {p : ℕ} [Fact p.Prime] (ι : w456366 →+* PadicAlgCl p)
    {e : w456366 →+* ℂ} {c c' : ℂ}
    {y y' : I → w456366} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a)) {b} (k : y b ≠ 0 ∧
      ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b)‖) :
    y' b ≠ 0 ∧ ∀ a, ‖ι (y' a)‖ ≤ ‖ι (y' b)‖ := by
  refine ⟨fun o => k.1 (by simpa [o, z] using h b), fun a => ?_⟩
  have : y b * y' a = y a * y' b := e.injective (mul_left_cancel₀ z (by
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, h, h]
    ring))
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 ((map_ne_zero ι).2 k.1))
  rw [← norm_mul, ← map_mul, this, map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (k.2 a) (norm_nonneg _)

theorem w392465 {n g : ℕ} {y : v892385 (Fin g) 8 → w456366} :
    w667936 n y ↔ ∀ (p : ℕ) [Fact p.Prime]
    (ι : w456366 →+* PadicAlgCl p), n < p → ∀ b : v892385 (Fin g) 8, ∃ b',
      (∃ l, 4 • (w680086 b' - w680086 b) = w099752 l) ∧ y b' ≠ 0 ∧
      ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have w305471 (b b' : v892385 (Fin g) 8) (t) :
    w881019 b' = w881019 b + 2 • t ↔
    4 • (w680086 b' - w680086 b) = w099752 t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h p _ ι lt b => ?_, fun h a b p _ ι lt => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨_, ⟨c, ⟨t, q⟩, rfl⟩, z, le⟩ := h a b p ι lt
    exact ⟨c, ⟨t, (w305471 b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h p ι lt b
    exact ⟨_, ⟨c, ⟨t, (w305471 b c t).2 q⟩, rfl⟩, z, le a⟩

theorem w719430 : w299474 := by
  rintro K _ A e g F Ω k n y n₂ k₀ ⟨s, N, N₀, low, up⟩ ⟨κ, w568087, hy⟩
  rw [w392465]
  obtain ⟨ε, hε⟩ := w418408.w587706 e
  obtain ⟨P, hP⟩ := s.w643088
  let j : w340506 (Fin g) →+ w552837.w967473 (w552837.w209709 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ w635763 Ω a) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    w552837.w244067 (A := w552837.w209709 A) (j := j) ⟨F.dim_eq, s,
    ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact w467943.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (w552837.w156334 _
          l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := w467943.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2,
        (w552837.w156334 _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩, N₀, hj⟩ hε
  have point (c : v892385 (Fin g) 8) :
    w940000 (w560311 c) = w680086 c := by
      ext <;> simp [w680086, w940000, w560311]
  have value (c) : κ * e (y c) = X.c * e (X.θ (w560311 c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.w457948.w456816 (w560311 c) :)
  have c₀ : X.c ≠ 0 := (w229436 X.w457948 0).elim fun _ => left_ne_zero_of_mul
  have w305471 (c c' : v892385 (Fin g) 8) :
    4 • (w560311 c' - w560311 c) ∈ w429632 _ ↔ ∃ l,
    4 • (w680086 c' - w680086 c) = w099752 l := by
    rw [w145018,
      show w940000 (4 • (w560311 c' - w560311 c)) = 4 • (w680086
      c' - w680086 c) by
        ext <;> simp [w680086, w940000, w560311]]
  refine ⟨fun h => ?_, fun h => ⟨F.dim_eq.le, fun w E lt γ ⟨E', f⟩ m R o => ?_⟩⟩
  · have key (p : ℕ) [Fact p.Prime] (ι : w456366 →+* PadicAlgCl p) (lt : n < p) :=
      (w597144 (ι := ι) b (by omega) (by decide) dvd_rfl).1 fun γ f m R o =>
        let E : w922753 (w877358.w980628 (ι.comp (algebraMap K w456366))) :=
          ⟨p, ι, fun _ => Iff.rfl⟩
        h.2 _ ⟨p, ι, E.above⟩ lt γ ⟨⟨p, ι, E.above⟩, f⟩ m R fun d =>
          o (Int.natCast_dvd_natCast.1 ((E.w522751 _).1 d))
    exact ⟨fun p _ ι lt c => ((key p ι lt).2 c).imp fun c' q =>
      ⟨(w305471 c c').1 q.1, w906315 ι c₀
      (fun a => (value a).symm) q.2⟩, fun w E γ R lt f => (key E.p E.e lt).1 γ f R⟩
  let D : w922753 w := ⟨E'.p, E'.e, E'.above⟩
  have eq : E'.p = E.p :=
    (Nat.prime_dvd_prime_iff_eq E'.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
    ((D.w522751 _).1 ((w922753.w522751 ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
  replace lt : n < E'.p := lt.trans_eq eq.symm
  exact (w597144 (ι := E'.e) b (by omega) (by
    decide) dvd_rfl).2 ⟨fun γ f R => h.2 w E' γ R lt f, fun c =>
    (h.1 _ E'.e lt c).imp fun c' q =>
      ⟨(w305471 c c').2 q.1, w906315 _ w568087 value q.2⟩⟩ γ f m R
      fun d => o ((D.w522751 _).2 (Int.natCast_dvd_natCast.2 d))

end w595962

end

section

open w403962.w732699
namespace w595962

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : v748001 g k C Γ}

theorem v748001.w697408 {l : w340506 (Fin g)} (hl : X.map l = 0)
    (t : w340506 (Fin g)) :
    w360844 1 (16 • l) (w360844 1 t (w498431 X.Ω)) = w244397
      (2 * w040172 ((16 : ℝ) • t) l) • w360844 1 t (w498431 X.Ω) := by
  conv_rhs => rw [← (v748001.w249923 (X := X)).2 l hl]
  rw [w089151, w089151, add_comm,
    w925503 _ t, w537319, w478646, smul_smul,
    ← w928827]
  congr 2
  push_cast
  ring

theorem w348252 : w176208 := by
  classical
  intro g k C _ Γ X F hF
  have key (s : Finset (v892385 (Fin g) (16 * k))) :
    ∀ c : _ → ℂ, F = ∑ b, c b • w360844 1 (w680086 b) (w498431 X.Ω) →
      (∀ b ∉ s, c b ≠ 0 → w101243 X.map.ker ((16 : ℝ) • w680086 b)) →
        F ∈ Submodule.span ℂ (Set.range X.v414582) := by
    induction s using Finset.induction with
    | empty =>
      refine fun c e hc => e ▸ sum_mem fun b _ => ?_
      rcases eq_or_ne (c b) 0 with h | h
      · simp [h]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ite_eq_left (hc b (by simp) h)⟩)
    | insert a s _ ih =>
      intro c e hc
      by_cases ha : w101243 X.map.ker ((16 : ℝ) • w680086 a)
      · exact ih c e fun b hb h => (eq_or_ne b a).elim (· ▸ ha) fun n => hc b (by simp [n, hb]) h
      obtain ⟨l, hl, ne⟩ :
        ∃ l, X.map l = 0 ∧
        1 - w244397 (2 * w040172 ((16 : ℝ) • w680086 a) l) ≠ 0 := by
        by_contra! h
        refine ha fun l hl =>
          (Complex.exp_eq_one_iff.1 (sub_eq_zero.1 (h l hl)).symm).imp fun n hn => ?_
        exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
          (show _ * (w040172 ((16 : ℝ) • w680086 a) l : ℂ) = _ * (n : ℂ) by
            linear_combination hn)
      refine ih (fun b => (1 - w244397 (2 * w040172 ((16 : ℝ) • w680086 a) l))⁻¹ *
        (c b *
        (w244397 (2 * w040172 ((16 : ℝ) • w680086 b) l) - w244397
          (2 * w040172 ((16 : ℝ) • w680086 a) l)))) ?_ fun b hb h => hc b ?_ ?_
      · have e' := hF.2 l hl
        conv_lhs at e' => rw [e, w823110]
        simp only [w001789, v748001.w697408 hl] at e'
        simp only [mul_smul, ← Finset.smul_sum, sub_smul, smul_sub, Finset.sum_sub_distrib, e',
          smul_comm (c _) (w244397 (2 * w040172 ((16 : ℝ) • w680086 a) l)), ← e]
        rw [← smul_sub, eq_inv_smul_iff₀ ne, sub_smul, one_smul]
      · exact fun m => (Finset.mem_insert.1 m).elim (fun n => h (by simp [n])) hb
      · exact fun z => h (by simp [z])
  obtain ⟨c, e⟩ := X.w499241.w358674 (m := 16 * k) ⟨8 * k, by
    ring⟩ (mul_ne_zero (by norm_num) X.ne_zero) hF.1
    (by simpa using hF.v262091.period)
  exact key Finset.univ c e fun b hb => absurd (Finset.mem_univ b) hb

end w595962

end

section

open w403962 w403962.w864268 w403962.v724242 w403962.v050459 w403962.v227629 w403962.w814108
namespace w595962

open NumberField IntermediateField

variable {L : w158202} [NumberField L] {p n : ℕ}

private theorem w055061 [Fact p.Prime] (h : ¬ (p : ℤ) ∣ discr L)
    (ι : w687479 →+* PadicAlgCl p) {γ : RingAut w687479}
    {z : w687479} (hz : z ∈ L) (ne : γ z ≠ z) :
    ∃ i, 1 ≤ ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖ := by
  obtain ⟨y, hy⟩ :=
    w877358.w366691 (w877358.w775669 h)
    (ι.comp ((γ : w687479 →+* w687479).comp (algebraMap L w687479)))
    (ι.comp (algebraMap L w687479)) fun e => ne (ι.injective (RingHom.congr_fun e ⟨z, hz⟩))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖)
    (have := (RingOfIntegers.basis L).index_nonempty; Finset.univ_nonempty)
  let j := algebraMap (𝓞 L) w687479
  exact ⟨i, (hy.trans_eq (one_mul _)).trans (w877358.w151391
    ((ι.comp ((γ : w687479 →+* w687479).comp j)).toAddMonoidHom -
    (ι.comp j).toAddMonoidHom) (norm_nonneg _) (fun k => (congrArg norm (map_sub ι _ _)).ge.trans
      (hi k (Finset.mem_univ k))) y)⟩

theorem w788670 : w030554 := fun L _ n => by
  refine ⟨fun h p hp hn c => ?_, fun h z hz p hp ι γ hn f => by_contra fun ne => ?_⟩
  · have := Fact.mk hp
    have : NumberField (⊥ : w158202) := {}
    refine w547925 (K := ⊥) (fun c => ?_) (fun w hw γ ⟨E, f⟩ z hz =>
      h z hz E.p E.e γ.1
      (hn.trans_eq ((Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 (Int.natCast_dvd_natCast.1
        ((w922753.w522751 ⟨E.p, E.e, E.above⟩ _).1 hw))).symm) f) (Int.natCast_dvd.1 c)
    rw [discr_eq_discr_of_algEquiv _ (botEquiv ℚ w687479), discr_rat] at c
    exact hp.not_dvd_one c
  obtain ⟨i, hi⟩ := w055061 (h p hp.out hn) ι hz ne
  exact hi.not_gt (by
    simpa using f _ (w877358.w914980 (ι.comp (algebraMap L w687479)) _))

end w595962

end

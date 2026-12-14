import P.M46926
import P.M27885
import P.M81176

namespace w595962

open w814108 w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module w357067 w357067.w664428

theorem w232854 {G : Type} [AddCommGroup G] {a b : ℕ} (h : a.Coprime b) {x : G} (ha : a • x = 0)
    (hb : b • x = 0) : x = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h (addOrderOf_dvd_of_nsmul_eq_zero ha)
    (addOrderOf_dvd_of_nsmul_eq_zero hb))

theorem w472312 {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q, n • Q = P)
    (f : AddMonoid.End G) (four : ∀ P, 4 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 2 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 2 ^ j • P = 0) : f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 4 * S := by
    choose q hq using div 4 four_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := four (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 4 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  obtain ⟨v, w573381⟩ := w094256.w555657 (R := AddMonoid.End G) k₀
  obtain ⟨U, hU⟩ := w573381 S
  obtain ⟨Q, rfl⟩ := div (2 ^ v) (by positivity) P
  have q := DFunLike.congr_fun (hU ▸ geom_sum_mul (1 + 4 * S) k) Q
  generalize 1 + 4 * S = f at *
  replace q : 2 ^ v • (f Q - Q + 2 • U (f Q - Q)) = 0 :=
    q.trans (sub_eq_zero.2 (h (j + v) Q (by rw [pow_add, mul_smul, o])))
  rw [smul_add, smul_comm, ← map_nsmul U, smul_sub, ← map_nsmul] at q
  have z : 2 ^ j • (f (2 ^ v • Q) - 2 ^ v • Q) = 0 := by rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  rw [← sub_eq_zero]
  generalize f (2 ^ v • Q) - 2 ^ v • Q = D at q z
  clear o
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r ?_
    rw [eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z, map_zero, neg_zero]

theorem w793211 (γ : RingAut w340002) (Z : Finset w340002) : ∃ k ≠ 0, ∀ z ∈ Z, (γ ^ k) z = z := by
  choose k k₀ h using fun z : w340002 => show ∃ k ≠ 0, γ ^ k • z = z by
    have i := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z |>.isIntegral
    obtain ⟨a, b, l, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => γ ^ n • z) (fun n =>
      Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero i, (Polynomial.aeval_algHom_apply (γ ^ n).toRingHom.toRatAlgHom z
        _).trans (by rw [minpoly.aeval, map_zero])⟩) ((minpoly ℚ z).rootSet_finite w340002)
    exact ⟨b - a, by omega, smul_left_cancel (γ ^ a) (by rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' l.le, e])⟩
  refine ⟨∏ z ∈ Z, k z, Finset.prod_ne_zero_iff.2 fun z _ => k₀ z, fun z m => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem k m
  rw [e, pow_mul]
  exact pow_mem (MulAction.mem_stabilizer_iff.2 (h z)) c

variable {K L M : w870640} [NumberField K] [NumberField L] [NumberField M] {A : w589644 K} {e : w340002 →+* ℂ} {ε : ℚ → w340002}
  {g p : ℕ} {X : Ab M e ε (Fin g)} {π : w811617 (Fin g) →+ w207321 A} [Fact p.Prime] {ι : w340002 →+* PadicAlgCl p}

omit [NumberField K] in
theorem w581231 {γ : v419327 K} {l : ℕ} (l₀ : l ≠ 0)
    (h : ∀ (N : ℕ) (P : w207321 A), ¬ p ∣ N → N • P = 0 → l • (γ • P - P) = 0) (N : ℕ) (P : w207321 A) (n : ¬ p ∣ N)
    (o : N • P = 0) : γ • P = P := by
  have pp : p.Prime := Fact.out
  obtain ⟨s, l, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd l₀ p pp.ne_one
  obtain ⟨Q, rfl⟩ : ∃ Q, l • Q = P := (w123946.v490912 K A l (right_ne_zero_of_mul l₀)).1 P
  refine sub_eq_zero.1 (w232854 ((pp.coprime_iff_not_dvd.2 n).pow_left s) ?_ ?_)
  · rw [smul_comm γ, ← smul_sub, ← mul_smul]
    exact h (N * l) Q (fun r => (pp.dvd_mul.1 r).elim n q) (by rw [mul_smul, o])
  · rw [smul_sub, smul_comm, o, smul_zero, sub_zero]

theorem w487763 {ι : Type} [Fintype ι] {n l : ℕ} {W φ} (z : w265173 (n := Fin n) (ι := ι) X π W φ l) (le : K ≤ L)
    (f : ∀ γ : v419327 L, w925012 ε π φ (w217432.v163401 le γ)) : ∃ Y : Ab L e ε (Fin n), ∀ γ : v419327 L,
      ((∀ (j : ℕ) (P : w207321 A), 2 ^ j • P = 0 → w217432.v163401 le γ • P = P) → ∀ j, w073952 Y.Φ γ (2 ^ j)) ∧
        ∀ a : w811617 (Fin n), ∃ a' : w811617 (Fin n), Y.Φ γ a = a' ∧ ∀ i, w217432.v163401 le γ • π (φ i a) = π (φ i a') := by
  classical
  obtain ⟨c, θ, w457948, law⟩ := z.v008408
  let w : v419327 L →* AddMonoid.End (v790910.w207321 A) :=
    (DistribMulAction.toAddMonoidEnd (v419327 K) (v790910.w207321 A)).comp (w217432.v163401 le)
  let ρ : ι → w811617 (Fin n) →+ v790910.w207321 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, w314287, hN⟩ := w663529.w876982 a
    obtain ⟨U, -, u⟩ := law _ (f γ) N w314287
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ w123946.w829584 (Fin n) := z.low
  have up : ∀ a ∈ w123946.w829584 (Fin n), ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := w480444 w ρ (w123946.w829584 (Fin n)) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, w269440⟩ := w239205.T.w459602.v804236 (r := 2) l z.iso.ne
  have fx : ∀ γ : v419327 L, (∀ (j : ℕ) (P : v790910.w207321 A), 2 ^ j • P = 0 → w217432.v163401 le γ • P = P) →
      ∀ j, w073952 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (w233640 (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := w269440
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have w691979 : w294945 ε θ Φ := by
    refine w667691 w457948 ⟨fun γ N w314287 => ?_, fun N w314287 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N w314287
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : w529675 (Fin n) N × ι => w357067.w409063.w371546 (ρ x.2 (w837989 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := w123946.w938414.w831976 w314287 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (w217432.v163401 le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.w774495.w420516.imp fun m hm γ i => fx γ (hm _ i)
  exact ⟨⟨θ, Φ, W, c, w691979, w457948⟩, fun γ => ⟨fx γ, fun a => (t γ a).imp fun _ h => ⟨hΦ γ _ _ h, h⟩⟩⟩

theorem w192507 (b : w269095 A X π) (t : p ≠ 2)
    (h : ∀ γ : v419327 K, w963085 ι 1 γ.1 → ∀ (j : ℕ) (P : w207321 A), 2 ^ j • P = 0 → γ • P = P) {γ : v419327 K}
    (f : w963085 ι 1 γ.1) : ∀ (N : ℕ) (P : w207321 A), ¬ p ∣ N → N • P = 0 → γ • P = P := by
  obtain ⟨W, φ, l, -, -, z, z₁, -⟩ := w188078 (n := Fin (8 * g)) b (Fintype.equivOfCardEq (by simp))
  have w313712 : ε (1 / 8) ^ 2 ^ 4 = 1 := e.injective (by
    rw [map_pow, X.w457948.ex, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, -, w816915⟩ := w512005 (K := K) (by norm_num) w313712
  have fin := w209888.w115726 w123946.v490912 A (by norm_num : 8 ≠ 0)
  obtain ⟨K₂, _, le₂, -, w660804⟩ := w235671
    ((DistribMulAction.toAddMonoidEnd (v419327 K) (w207321 A)).comp (w217432.v163401 le₁)) fin le_rfl
    ((w209888.w962414 fin).imp fun S k γ => k (w217432.v163401 le₁ γ))
  obtain ⟨Y, hY⟩ := w487763 z (le₁.trans le₂) fun γ =>
    z₁ _ ⟨(w660804 (w217432.v163401 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  let E : v200799 (w711555.v113605 (ι.comp (algebraMap K w340002))) := ⟨p, ι, fun _ => Iff.rfl⟩
  have h₁ := w816915 γ (v297605.w250224 E (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
    (Nat.Prime.dvd_of_dvd_pow Fact.out (Int.natCast_dvd_natCast.1 ((E.w093269 _).1 d))))) f w313712)
  have h₂ := (w660804 ⟨γ.1, h₁⟩).2 (h γ f 3)
  have u (τ : v419327 K₂) (i : w963085 ι 1 τ.1) := (hY τ).1 (h (w217432.v163401 (le₁.trans le₂) τ) i)
  refine w581231 z.iso.ne fun N P n o => ?_
  obtain ⟨a, rfl⟩ := b.w069986 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _), o⟩)
  obtain ⟨x, hx⟩ := z.w069986 fun _ => a
  obtain ⟨y, y₁, y₂⟩ := (hY ⟨γ.1, h₂⟩).2 x
  have := z.up _ (QuotientAddGroup.eq_iff_sub_mem.1 (y₁.symm.trans (w462288 Y t (by decide) dvd_rfl
    (w444672 Y t (by decide) dvd_rfl u)
    (τ := ⟨γ.1, h₂⟩) f (u ⟨γ.1, h₂⟩ f 5) n x ((QuotientAddGroup.eq_zero_iff (N • x)).2
      (z.low _ fun i => by rw [map_nsmul, map_nsmul, hx, o]))))) 0
  rw [map_nsmul, map_sub, map_sub, ← y₂, hx] at this
  exact this

theorem w597144 (b : w269095 A X π) (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (w763354 : 8 ∣ r) :
    (∀ γ : v419327 K, w963085 ι 1 γ.1 → ∀ (N : ℕ) (P : w207321 A), ¬ p ∣ N → N • P = 0 → γ • P = P) ↔
      (∀ γ : v419327 K, w963085 ι 1 γ.1 → ∀ P : w207321 A, 4 • P = 0 → γ • P = P) ∧
        w357067.K.w161820 ι fun c : w529675 (Fin g) r => X.θ (w837989 c) := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 2 ^ j := fun d => t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 2), w444672 X t r₀ w763354 fun τ f j y o => ?_⟩,
    fun ⟨four, u⟩ _ => w192507 b t fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (w232854 ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.w670872 τ (w217432.v163401 b.le τ) rfl (p ^ s • a) (p ^ s • a) (h (w217432.v163401 b.le τ) f (m * 2 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (2 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.w691979.cont 32 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := w793211 γ.1 (S ∪ Finset.univ.image fun i => (β i : w340002))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z := fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : w963085 ι 1 (γ ^ k).1 := by simpa only [one_pow] using w152963 f k
  refine w472312 (fun n z => (w123946.v490912 K A n z).1) (DistribMulAction.toAddMonoidEnd _ _ γ) (four γ f) k₀
    fun j P o => ?_
  rw [← map_pow]
  refine w581231 m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ := b.w069986 (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.w069986 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1 ((b.w670872 ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (w462288 X t r₀ w763354 u (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end w595962

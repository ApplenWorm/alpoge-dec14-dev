import P.M76889
import P.M96979

set_option autoImplicit false
noncomputable section
namespace w581521.H.w752667
open MvPolynomial w581521.H.w068517 w581521.H.w638885 w581521.w063846 w810138.w250134
open w581521.N (w385834 w231743)
open w810138.F (v343061)
variable {D : w063846} {C : D.v410370} {ζ : ℂ} {m l Y n : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]

def up (T : Fin 1 ⊕ Fin n → L) (E : ℕ) : Fin 1 ⊕ Fin n → L := Sum.elim (fun _ => T (.inl 0) ^ E) fun r => T (.inr r)
section
variable {T : Fin 1 ⊕ Fin n → L} {E : ℕ}
theorem w112340 (s) : up T E s ∈ w455416 T := by
  rcases s with s | s
  exacts [pow_mem (w237514 T _) E, w237514 T _]
theorem w744000 (w465394 : 0 < E) (s) : T s ∈ w455416 (up T E) := by
  rcases s with s | s
  exacts [Subsingleton.elim 0 s ▸ w821451 w465394 (w237514 (up T E) (.inl 0)), w237514 (up T E) (.inr s)]
theorem w332248 (w465394 : 0 < E) (g : L ≃ₐ[v436134 (up T E)] L) (a : L) (h : a ∈ w455416 T) : g a ∈ w455416 T :=
  w880779 (.id L) w112340 (w961592 (g : L →+* L) (w521144 g) (w880779 (.id L) (w744000 w465394) h))
theorem w432652 (w465394 : 0 < E) (hT : IsTranscendenceBasis ℚ T) : IsTranscendenceBasis ℚ (up T E) := w340776 hT fun s => w727165 (w744000 w465394 s)
theorem w391106 (w465394 : 0 < E) (hT : IsTranscendenceBasis ℚ T) {F : Type} [Field F] (φ : w455416 T →+* F) (s : F →+* F)
    (h : ∀ r, s (val φ (up T E r)) = val φ (up T E r)) : ∃ g : L ≃ₐ[v436134 (up T E)] L, ∀ b ∈ w455416 T, s (val φ b) = val φ (g b) := by
  have := (w432652 w465394 hT).isAlgebraic_field
  obtain ⟨g, hg⟩ := w581521.N.w588012 (w332248 w465394) φ (s.comp φ) fun b ⟨k, e⟩ => by
    obtain ⟨f, hf⟩ := (w042532 (w432652 w465394 hT).1).w298752 (b := k) (e ▸ w925199.1 (w880779 (.id L) (w744000 w465394) b.2))
    rw [← v013988 φ, ← v013988 (s.comp φ), ← e, ← hf]
    exact (w921950 φ w112340 f).trans (.trans (by simp only [w241358, h]) (w921950 _ w112340 f).symm)
  exact ⟨g, fun b hb => by rw [w273828 φ hb, w273828 φ (w332248 w465394 g b hb)]; exact hg ⟨b, hb⟩⟩
end

structure v568754 (Λ : w046264 C ζ m l Y) (c₀ : Fin (C.r 3)) (p : w295602 D.n ℝ) (Ψ : Finset K) (t : Fin n → K) (N e M ν : ℕ) (a : K → ℕ)
    (i : K →+* L) (J : L →+* ℂ) (T : Fin 1 ⊕ Fin n → L) (u : Option (Fin (C.r 3)) → L) (V : Λ.A → L) : Prop where
  hm : w273445
  hz : w182391 C ζ
  hp : p ∈ D.X
  p0 : C.θ 3 p c₀ ≠ 0
  tow : w145762 Ψ N e a t
  bas : IsTranscendenceBasis ℚ T
  mon : ∀ r, i (t r) = T (.inl 0) ^ (e * Nat.card Λ.G * a (t r)) * T (.inr r)
  M0 : 0 < M
  e0 : 0 < e * Nat.card Λ.G
  ju : ∀ o, J (u o) = w872534 C ζ c₀ p o ∧ (u o = 0 ∨ ∃ ψ ∈ Ψ, M * u o = i ψ)
  w888800 : ∀ x, J (V x) = Λ.U c₀ p x ∧ ν * V x ∈ w455416 T
variable {Λ : w046264 C ζ m l Y} {c₀ : Fin (C.r 3)} {p : w295602 D.n ℝ} {Ψ : Finset K} {t : Fin n → K} {N e M ν : ℕ} {a : K → ℕ}
  {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  (S : v568754 Λ c₀ p Ψ t N e M ν a i J T u V) {W : ValuationSubring L}
include S

theorem v568754.v089970 (ι : L →+* L) (h : ∀ ψ ∈ Ψ, ι (i ψ) = i ψ) : ∃ g, ∀ x, ι (V x) = Λ.w731930 g V x := by
  have v : ∀ y, val ((J.comp ι).comp (⊤ : Subring L).subtype) y = J (ι y) := fun y => w273828 _ (Subring.mem_top y)
  refine (spec S.hm S.hz Λ S.hp S.p0 S.hp S.p0 J (fun o => (S.ju o).1) (fun x => (S.w888800 x).1) _ (fun _ => Subring.mem_top _)
    (fun _ => Subring.mem_top _) fun o => (v _).trans (.trans (congrArg J ?_) (S.ju o).1)).imp fun g e x =>
      J.injective (((v _).symm.trans (e x)).trans (S.w888800 _).1.symm)
  obtain e | ⟨ψ, b, e⟩ := (S.ju o).2
  · rw [e, map_zero]
  · exact mul_left_cancel₀ (Nat.cast_ne_zero.2 S.M0.ne') (by rw [e, ← h ψ b, ← e, map_mul, map_natCast])
theorem v568754.w482918 (r) : i (t r) ∈ w455416 T := S.mon r ▸ mul_mem (pow_mem (w237514 T _) _) (w237514 T _)
theorem v568754.w327397 {ψ} (h : ψ ∈ Ψ) : N * i ψ ∈ w455416 T := by simpa using w880779 i S.w482918 (S.tow.2.2.1 ψ h)
theorem v568754.w470091 (ι : L ≃+* L) (h : ∀ s, ι (up T (e * Nat.card Λ.G) s) = up T (e * Nat.card Λ.G) s) (r) : ι (i (t r)) = i (t r) := by
  rw [S.mon, pow_mul, map_mul, map_pow]
  exact congrArg₂ (· ^ _ * ·) (h (.inl 0)) (h (.inr r))
theorem v568754.w649682 (ι : L ≃+* L) (h : ∀ r, ι (i (t r)) = i (t r)) (P : L → Prop) (mul : ∀ x ∈ w455416 T, ∀ y ∈ w455416 T, P x → P (x * y))
    (h1 : ∀ ψ ∈ Ψ, P (ι (N * i ψ) - N * i ψ)) (h2 : ∀ ψ ∈ Ψ, ¬ P (N * (N * i ψ))) : ∀ ψ ∈ Ψ, ι (i ψ) = i ψ := by
  refine ((S.tow.2.2.2 L i).1 ι h).2.resolve_right fun ⟨ψ, b, ψ', b', c, d, e⟩ => h2 ψ' b' ?_
  have := mul _ (sub_mem (by simpa using w880779 (ι.toRingHom.comp i) (fun r => (h r).symm ▸ S.w482918 r) (S.tow.2.2.1 ψ b)) (S.w327397 b)) _
    (w880779 i S.w482918 d) (h1 ψ b)
  rwa [map_mul, map_natCast, ← mul_sub, mul_assoc, e] at this

theorem v568754.w420516 (w723203 : w581521.N.w632331) (hψ : ∀ O, w385834 (w059768 T) W O → ∀ ψ ∈ Ψ, ∃ k, O.valuation (i ψ) = O.valuation (T (.inl 0)) ^ k) {NF : ℕ}
    (fr : ∀ O : ValuationSubring ℂ, O.valuation (NF : ℂ) = 1 → (∀ c, v343061 (C.θ 3) c₀ p c ∈ O) →
      (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, v343061 (C.θ 3) c₀ p c) = 1) →
      ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ p (a, ω) - Λ.U c₀ p (a, ω')) < 1) → ω = ω')
    (un : W.valuation ((N * M * ν * NF : ℕ) : L) = 1) (x) : w581013 T W (ν * V x) := fun O w456816 => by
  classical
  obtain ⟨π, hπ, o⟩ := w456816.1
  have w958869 : ∀ b ∈ w455416 T, b ∈ O := fun b h => (w912447 _).1 (w925199.1 h) O fun f => (o f).1
  have le := fun b h => (O.valuation_le_one_iff b).2 (w958869 b h)
  refine ⟨w958869 _ (S.w888800 x).2, fun g hg => ?_⟩
  rw [map_mul, map_natCast]
  refine congrArg _ ?_
  obtain h | h := (le _ (w237514 T (.inl 0))).eq_or_lt
  swap
  · obtain ⟨κ, w456038, w475049, -, w824431⟩ := w723203 _ L T S.bas (.inl 0) _ O {V x} g S.e0 (o.v084743 hπ X_prime
      (hπ.associated_of_dvd X_prime ((o _).2.1 (by simpa using h))).symm.dvd) (w521144 g) fun b h => hg b (w925199.1 h)
    obtain ⟨γ, hγ⟩ := S.v089970 (κ ^ e).toRingHom ((S.tow.2.2.2 L i).1 κ (S.w470091 κ (Sum.forall.2 ⟨fun _ => w456038, fun _ => w475049 _ nofun⟩))).1
    have : ∀ k x, ((κ ^ e) ^ k) (V x) = Λ.w731930 (γ ^ k) V x := fun k => by
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih => exact fun x => by rw [pow_succ, pow_succ]; exact (congrArg ((κ ^ e) ^ k) (hγ x)).trans (ih _)
    exact (w824431 _ (Finset.mem_singleton_self _)).trans (by rw [pow_mul, this, pow_card_eq_one']; rfl)
  have u1 : O.valuation ((N * M * ν * NF : ℕ) : L) = 1 := (le _ (natCast_mem _ _)).eq_or_lt.resolve_right fun l =>
    (w456816.2 _ (w925199.1 (natCast_mem _ _)) l).ne un
  have w820613 := w709757 (a := N) ⟨M * ν * NF, by ring⟩ u1
  have w725338 : ∀ ψ ∈ Ψ, O.valuation (i ψ) = 1 := fun ψ b => (hψ O w456816 ψ b).elim fun k e => by rw [e, h, one_pow]
  obtain ⟨γ, hγ⟩ := S.v089970 g (S.w649682 g (fun r => by rw [S.mon]; simp [w521144]) (O.valuation · < 1)
    (fun x _ y b c => by rw [mul_comm, map_mul]; exact w581521.N.w718029 (le y b) c) (fun ψ b => hg _ (w925199.1 (S.w327397 b)))
    fun ψ b => by simp [w820613, w725338 ψ b])
  obtain ⟨O', hO⟩ := v202846 (J.comp O.subtype) (J.injective.comp Subtype.val_injective) O.subtype O fun x => x.2
  have one : ∀ y, O.valuation y = 1 → O'.valuation (J y) = 1 := fun y e => by
    have := hO ⟨y, (O.valuation_le_one_iff _).1 e.le⟩
    exact ((O'.valuation_le_one_iff _).2 this.1).eq_or_lt.resolve_right fun l => (this.2.1 l).ne e
  have w916375 : ∀ c, v343061 (C.θ 3) c₀ p c ≠ 0 → O'.valuation (v343061 (C.θ 3) c₀ p c) = 1 := fun c ne => by
    obtain ⟨e, z | ⟨ψ, b, z⟩⟩ := S.ju (some c)
    · exact (ne (e.symm.trans (by rw [z, map_zero]))).elim
    refine (congrArg _ e.symm).trans (one _ ?_)
    rw [← w725338 ψ b, ← z, map_mul, w709757 (a := M) ⟨N * ν * NF, by ring⟩ u1, one_mul]
  obtain ⟨Q, w087246, w105579⟩ := (v381367 C).model.w344779 p S.hp
  refine (hγ x).trans (congrArg (fun ω => V (x.1, ω)) (fr O' (map_natCast J NF ▸ one _ (w709757 (dvd_mul_left _ _) u1)) (fun c => ?_)
    ⟨Q, w087246, ?_⟩ _ _ fun b => ?_))
  · exact (eq_or_ne (v343061 (C.θ 3) c₀ p c) 0).elim (fun e => e ▸ zero_mem _) fun e => (O'.valuation_le_one_iff _).1 (w916375 c e).le
  · rw [map_prod]
    exact Finset.prod_eq_one fun c h => w916375 c (div_ne_zero (Finset.prod_ne_zero_iff.1 w105579 c h) S.p0)
  have := hg _ (w925199.1 (S.w888800 (b, x.2)).2)
  rw [map_mul, map_natCast, ← mul_sub, map_mul, w709757 (a := ν) ⟨N * M * NF, by ring⟩ u1, one_mul] at this
  have := (hO ⟨_, (O.valuation_le_one_iff _).1 this.le⟩).2.2 this
  rw [← (S.w888800 _).1, ← (S.w888800 _).1, ← map_sub]
  exact (congrArg (fun y => O'.valuation (J (y - V (b, x.2)))) (hγ (b, x.2))).symm.trans_lt this

def v568754.H (W : ValuationSubring L) : Subgroup ((L ≃ₐ[v436134 (up T (e * Nat.card Λ.G))] L) × Λ.G) where
  carrier := {z | (∀ b ∈ w455416 T, W.valuation (z.1 b - b) < 1) ∧ ∀ x, z.1 (V x) = Λ.w731930 z.2 V x}
  one_mem' := ⟨by simp, fun _ => rfl⟩
  mul_mem' := fun {y z} ⟨a, b⟩ ⟨c, d⟩ => ⟨fun x h => by
    simpa using W.valuation.map_add_lt (a _ (w332248 S.e0 z.1 x h)) (c x h), fun x => (congrArg y.1 (d x)).trans (b _)⟩
  inv_mem' := fun {z} ⟨a, b⟩ => ⟨fun x h => by
    rw [W.valuation.map_sub_swap]; simpa using a _ (w332248 S.e0 z.1⁻¹ x h), fun x => z.1.symm_apply_eq.2 (by
      simpa [w046264.w731930] using (b (x.1, z.2.1⁻¹ x.2)).symm)⟩
theorem v568754.v874003 (g : L ≃ₐ[v436134 (up T (e * Nat.card Λ.G))] L) : (g (T (.inl 0)) / T (.inl 0)) ^ (e * Nat.card Λ.G) = 1 := by
  rw [div_pow, ← map_pow]
  exact (div_eq_one_iff_eq (pow_ne_zero _ (S.bas.1.ne_zero _))).2 (w521144 g (.inl 0))
theorem v568754.v516095 (pu : w952300) (hT : ∀ s, T s ∈ W) (un : ∀ x, w581013 T W (ν * V x)) (w087680 : W.valuation ((e * Nat.card Λ.G : ℕ) : L) = 1)
    (top : ∀ x x', V x ≠ V x' → ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (w059768 T) (ν * (V x - V x')) = 0 ∧
      μ.degree = (Q.coeff 0).totalDegree ∧ ¬ W.valuation (((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ : ℤ) : L) < 1)
    {y z} (hy : y ∈ S.H W) (hz : z ∈ S.H W) {k s : ℕ}
    (h : W.valuation ((y.1 (T (.inl 0)) / T (.inl 0)) ^ k - (z.1 (T (.inl 0)) / T (.inl 0)) ^ s) < 1) : y.2 ^ k = z.2 ^ s := by
  have w022064 : ∀ {x x' : L}, x ^ (e * Nat.card Λ.G) = 1 → x' ^ (e * Nat.card Λ.G) = 1 → W.valuation (x - x') < 1 → x = x' := fun a b c => by
    have r1 := w810138.w557246.w725485 W.valuation S.e0.ne' b
    have w575353 := W.valuation.ne_zero_iff.1 (r1.trans_ne one_ne_zero)
    exact (div_eq_one_iff_eq w575353).1 (w810138.w557246.w233758 W.valuation w087680 (by rw [div_pow, a, b, div_one])
      (by rwa [div_sub_one w575353, map_div₀, r1, div_one]))
  have w857491 : ∀ z ∈ S.H W, ∀ k : ℕ, (z.1 ^ k) (T (.inl 0)) = (z.1 (T (.inl 0)) / T (.inl 0)) ^ k * T (.inl 0) := fun z hz k => by
    have f := w022064 (by rw [← map_pow, S.v874003, map_one]) (S.v874003 z.1) (hz.1 _ (w821451 S.e0 (S.v874003 z.1 ▸ one_mem _)))
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, f, pow_succ, mul_assoc, div_mul_cancel₀ _ (S.bas.1.ne_zero _)]
  obtain ⟨d1, d2⟩ := mul_mem (inv_mem (pow_mem hz s)) (pow_mem hy k)
  obtain ⟨g, hg⟩ := w810138.w527224.w497977.w240783 S.bas (.id L) (((z ^ s)⁻¹ * y ^ k).1 : L →+* L) (Sum.forall.2 ⟨fun r =>
    Subsingleton.elim 0 r ▸ (z.1 ^ s).symm_apply_eq.2 ((w857491 y hy k).trans (.trans (congrArg (· * _) (w022064
      (by rw [pow_right_comm, S.v874003, one_pow]) (by rw [pow_right_comm, S.v874003, one_pow]) h)) (w857491 z hz s).symm)), fun r =>
      w521144 (T := up T _) _ (.inr r)⟩)
  refine (inv_mul_eq_one.1 (Subtype.ext (Equiv.ext fun ω => w886124 Λ S.hp S.p0 fun b => ?_))).symm
  rw [← (S.w888800 _).1, ← (S.w888800 _).1]
  refine congrArg J (by_contra fun ne => ?_)
  obtain ⟨Q, μ, w087246, w105579, w358612⟩ := top _ _ ne
  refine w358612 (pu _ L T S.bas W g _ Q μ hT (fun b h => (congrArg (fun y => W.valuation (y - b)) (hg b)).trans_lt (d1 b (w925199.2 h)))
    (un (b, ω)) (.trans (congrArg (Q.eval₂ (w059768 T)) ?_) w087246) w105579)
  rw [map_mul, map_natCast, ← mul_sub]
  exact congrArg (fun y => (ν : L) * (y - V (b, ω))) ((hg _).trans (d2 (b, ω)))

end w581521.H.w752667

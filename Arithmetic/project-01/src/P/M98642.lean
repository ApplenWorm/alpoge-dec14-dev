import P.M47078
import P.M13217

namespace w595962

open w242173.K w123946 w892023 Matrix

variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem w544855.v576004 (X : w544855 g k Γ) {W : Matrix (Fin h) (Fin h) ℂ} (hW : w421579 W) {ι : Type} [Fintype ι]
    {φ : ι → w811617 (Fin h) →ₗ[ℚ] w811617 (Fin g)} (linear : ∀ i, ∃ N : Matrix (Fin g) (Fin h) ℂ, ∀ a,
      w443008 X.Ω (v382633 (φ i a)) = N *ᵥ w443008 W (v382633 a)) (isometry : ∀ a b, ∑ i, w419095 (φ i a) (φ i b) = w419095 a b)
    {L : AddSubgroup (w811617 (Fin h))} {l : ℕ} (l₀ : l ≠ 0) (up : ∀ a ∈ L, ∀ i, l • φ i a ∈ X.lattice) (σ : Γ)
    {u : AddMonoid.End (w811617 (Fin h) ⧸ L)} (w938192 : ∀ a a' : w811617 (Fin h), u a = a' → ∀ i,
      X.action σ (l • φ i a : w811617 (Fin g)) = (l • φ i a' : w811617 (Fin g))) :
    (∀ a b, ∃ n ≠ 0, ∀ a' b', w492574 u n a a' → w492574 u n b b' → σ.1 (ex (w419095 a b : ℚ)) = ex (w419095 a' b' : ℚ)) ∧
      ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', w463289 W L (r ^ 2) F ∧ w463289 W L (r ^ 2) F' ∧ w276763 σ.1 u F F' := by
  have power (f : ι → ℂ) : ex (∑ i, f i) = ∏ i, ex (f i) := by
    rw [ex, Finset.mul_sum, Complex.exp_sum]
    rfl
  have w727026 (n : ι → ℕ) (n₀ : ∀ i, n i ≠ 0) (s : ℕ) {a a'} (m : w492574 u ((∏ i, n i) * l) a a') (i) :
      w492574 (X.action σ) (n i) (s • φ i a) (s • φ i a') := by
    have z := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => n₀ i
    refine w492574.v873494 z (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) ?_
    have e (x) : ((∏ i, n i : ℕ) : ℚ)⁻¹ • s • φ i x = s • l • φ i ((((∏ i, n i) * l : ℕ) : ℚ)⁻¹ • x) := by
      rw [smul_comm, map_smul, ← Nat.cast_smul_eq_nsmul ℚ l, smul_smul (l : ℚ), Nat.cast_mul, _root_.mul_inv_rev,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 l₀)]
    rw [w492574, e, e, QuotientAddGroup.mk_nsmul, map_nsmul, w938192 _ _ m, QuotientAddGroup.mk_nsmul _ _ s]
  refine ⟨fun a b => ?_, ?_⟩
  · choose n n₀ hn using fun i => X.pairing σ (φ i a) (φ i b)
    refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀, fun a' b' ha hb => ?_⟩
    rw [← isometry, ← isometry a', Rat.cast_sum, Rat.cast_sum, power, power, map_prod]
    exact Finset.prod_congr rfl fun i _ => hn i _ _ (by simpa using w727026 n n₀ 1 ha i) (by simpa using w727026 n n₀ 1 hb i)
  obtain ⟨r, r₀, F, F₀, F', hF, hF', c⟩ := X.conjugate σ
  obtain ⟨t, ht⟩ := not_forall.1 (mt (w416337 X.w499241 hF.1) F₀)
  obtain ⟨m, m₀, hm⟩ : ∃ m : ℕ, m ≠ 0 ∧ m • t ∈ X.lattice := (w663529.w876982 t).elim fun m hm =>
    ⟨k * m, mul_ne_zero X.ne_zero hm.1, mul_smul k m t ▸ X.exponent _ hm.2⟩
  obtain ⟨t', move⟩ := X.w292467 σ (mul_ne_zero two_ne_zero m₀) t
  have hm' : m • t' ∈ X.lattice := by
    have := w492574.v873494 (mul_ne_zero two_ne_zero m₀) (one_dvd _) move
    simp only [w492574, Nat.cast_one, inv_one, one_smul] at this
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at hm ⊢
    rw [← this, ← map_nsmul, hm, map_zero]
  choose T hT using fun i => w001332 ((m * l) • φ i)
  choose A hA using linear
  have s (x y) : ∑ i, (r ^ 2 : ℕ) * sym (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * sym x y :=
    w983094.induction_on₂ (p := fun x y => ∑ i, (r ^ 2 : ℕ) * sym (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
        simp only [hT, w134848]
        rw [← isometry, Rat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [w475927, LinearMap.smul_apply, map_nsmul]
        simp only [nsmul_eq_mul]
        push_cast
        ring) x y
  have form {G x} (hG : w463289 X.Ω X.lattice (r ^ 2) G) (hx : m • x ∈ X.lattice) :
      w463289 W L ((r * (m * l)) ^ 2) fun a => ∏ i, v159054 (r ^ 2 : ℕ) (v382633 x) G (T i a) := by
    have small := w463289.v414582 (L := X.lattice.map (nsmulAddMonoidHom m)) (t := x) X.w499241
      ⟨hG.1, fun _ ⟨y, hy, e⟩ => e ▸ hG.2 _ (nsmul_mem hy m)⟩ fun _ ⟨y, hy, e⟩ => by
        obtain ⟨z, hz⟩ := w938414.w622947 (X.le hx) (X.le hy)
        refine ⟨(r ^ 2 : ℕ) * z, ?_⟩
        simp only [← e, Int.cast_mul, Int.cast_natCast, ← hz, w475927, nsmulAddMonoidHom_apply, map_nsmul,
          LinearMap.smul_apply]
    refine ⟨w750543.v227210 hW (l := fun _ => (r ^ 2 : ℕ)) (fun _ => X.w499241) (fun _ => small.1) (fun i => (T i).toLinearMap)
      (fun i => (m * l) • A i) (fun i x => w983094.induction_on (p := fun x => w443008 X.Ω (T i x) =
        ((m * l) • A i) *ᵥ w443008 W x) x (isClosed_eq (by unfold w443008 w040329; fun_prop) (by unfold w443008 w040329; fun_prop))
          fun a => ?_) s, fun w hw => funext fun x => ?_⟩
    · obtain ⟨P, hP⟩ := X.w499241.w867373
      rw [hT, smul_mulVec, ← hA, ← hP, ← map_nsmul]
      exact congrArg P (map_nsmul (AddMonoidHom.mk' v382633 w715514) _ _)
    rw [v159054, ← Complex.ofReal_mul, ← s, Complex.ofReal_sum, power, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, hT, Complex.ofReal_mul]
    exact congrFun (small.2 _ ⟨_, up w hw i, (mul_smul m l _).symm⟩) _
  refine ⟨_, mul_ne_zero r₀ (mul_ne_zero m₀ l₀), _, Function.ne_iff.2 ⟨0, Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (w384488 _) (by rwa [map_zero, zero_add])⟩, _, form hF hm, form hF' hm', fun a => ?_⟩
  choose n n₀ hn using fun i => w862492 hF' c m₀ hm move ((m * l) • φ i a)
  refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀, fun a' ha => ?_⟩
  simp only [map_prod, hT]
  exact Finset.prod_congr rfl fun i _ => hn i _ (w727026 n n₀ _ ha i)

end w595962

import P.M59104
import P.M53215
set_option autoImplicit false

noncomputable section
namespace w228282.w954241
open Matrix Complex w810138 w810138.w557246 w810138.w250134 w228282.w642562
open w810138.w527224 (v574918 w977481)
open w810138.w954241 (w780342)
variable {g r M : ℕ}

section
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
theorem w451013 (j : L →+* ℂ) : ∃ O : ValuationSubring ℂ, ∀ a, v a ≤ 1 → j a ∈ O ∧ (O.valuation (j a) = 1 ↔ v a = 1) := by
  obtain ⟨O, h, loc⟩ := IsLocalRing.exists_factor_valuationRing (j.comp v.valuationSubring.subtype)
  exact ⟨O, fun a b => ⟨h ⟨a, b⟩, (O.valuation_eq_one_iff ⟨_, h ⟨a, b⟩⟩).symm.trans
    ((isUnit_map_iff ((j.comp v.valuationSubring.subtype).codRestrict O.toSubring h) ⟨a, b⟩).trans
      ((v.valuationSubring.valuation_eq_one_iff ⟨a, b⟩).trans v.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.symm))⟩⟩

theorem w770632 (l : ℕ) : v139598 l (1 : v460876 (g + r) ℤ) :=
  ⟨(submatrix_one _ w522753).symm.subst
    (motive := (w217070 32 · 1)) (w047994.w696348 _ _), by rw [transpose_one, one_mul, mul_one]; exact w047994.w696348 _ _,
    fun j => ⟨funext fun i => by simp [Matrix.one_apply, Pi.single_apply, eq_comm], fun i =>
      ⟨0, one_apply_ne ((w694113 g r).injective.ne (a₂ := .inr (.inr j)) (by simp))⟩⟩⟩

theorem w684837 (w606828 : w785727) (w187008 : w085977) {l : ℕ} (lw : Lw g M) (M0 : 0 < M) (hl : Odd l) (w687516 : ∀ n : ℕ, n ≠ 0 → v n = 1)
    (j : L →+* ℂ) {c₀ : w529675 g M} {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (h0 : w228282.co M T (none, c₀) ≠ 0) {u : v574918 (g + r) → L}
    (hu : ∀ a, j (u a) = w204465 l c₀ T a) {x : w247873 g r M → L} (hx : ∀ c, j (x c) = F.v343061 (w228282.co M) (none, c₀) T c) {σ : L → L}
    {s : ℂ ≃+* ℂ} (hs : ∀ a, s (j a) = j (σ a)) (s1 : s (w642562.w882505 M) = w642562.w882505 M) (s2 : s (w977481 (2 * l) 1) = w977481 (2 * l) 1)
    (f : ∀ c, σ (x c) = x c) (b : ∀ c, v (x c) ≤ 1) {Q : Finset (w247873 g r M)} (q : w161086 Q) (t : ∀ c ∈ Q, v (x c) = 1)
    (e : ∀ a, w720778 l a → v (σ (u a) - u a) < 1) (a : v574918 (g + r)) (ha : w720778 l a) : σ (u a) = u a := by
  have w702372 := hl.pos
  obtain ⟨O, hO⟩ := w451013 v j
  obtain ⟨A, -, k, hk⟩ := w606828 g r M lw s c₀ T hT T hT h0 s1 fun c => by rw [← hx, hs, f]
  obtain ⟨p, hk⟩ := hk l _ (by positivity) dvd_rfl
  obtain ⟨d, hd⟩ := lw.1
  have z : (w642562.w882505 M ^ k) ^ (M * l) ^ 3 = 1 := by
    have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← pow_mul, w642562.w882505, w571579, hd]
    exact (congrArg ex (by push_cast; field_simp; ring)).trans (w994896.w158689 (8 * k * d * l ^ 3))
  have y := w687516 (M * l) (by positivity)
  have := (w187008 g r M l c₀ lw.1 hl T hT _ O 1 _ (by simpa using (hO _ y.le).2.2 y) (w725485 _ (by positivity) z)
    ⟨fun c => hx c ▸ (hO _ (b c)).1, Q, q, fun c h => hx c ▸ (hO _ (b c)).2.2 (t c h)⟩ (w770632 l) (p s2) fun a h => by
      have := hO _ (e a h).le
      rw [one_mulVec, ← hk, ← hu, hs, Valuation.map_sub_swap, ← map_sub]
      exact ((O.valuation_le_one_iff _).2 this.1).lt_of_ne fun x => (e a h).ne (this.2.1 x)).2 ⟨3, z⟩ a ha
  rw [one_mulVec, ← hk, ← hu, hs] at this
  exact (j.injective this).symm
end

theorem w098768 (w606828 : w785727) (w187008 : w085977) (w905690 : w867174) (aut : F.w781405) : w192008 := by
  intro g r M m n lw L _ _ _ I c₀ _ t S X Z T ξ ev N _ Y J 𝒮 Γ ρ G l D C hl ok O w802905 w538570 w179563 ι ι' ne
  have M0 : 0 < M := (lw.2.1 g (.inl rfl)).elim fun _ h => h.elim fun _ h => h.1.w441847.1
  obtain ⟨c, w905690⟩ := w905690 g r M m n lw
  obtain ⟨w617143, w020316, -⟩ := w905690 L I c₀ _ t S X Z T ξ ev N G l D hl ok
  have al : Algebra.IsAlgebraic (v436134 T) L := D.mod.basis.isAlgebraic_field
  have : IsAlgClosure (v436134 T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K l T ξ →ₐ[v436134 T] L, ∃ σ : L ≃ₐ[v436134 T] L, ∀ b : G.K l T ξ, σ b = ι b := fun ι =>
    ⟨.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _), ι.liftNormal_commutes L⟩
  obtain ⟨σ₁, h1⟩ := ext ι
  obtain ⟨σ₂, h2⟩ := ext ι'
  have w377402 : ∀ i, T i ∈ v436134 T := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have fx : ∀ σ : L ≃ₐ[v436134 T] L, ∀ a ∈ v436134 T, σ a = a := fun σ a h => σ.commutes ⟨a, h⟩
  have w246276 : ∀ σ : L ≃ₐ[v436134 T] L, ∀ a ∈ w377109 T, σ a ∈ w377109 T := fun σ a => w132351 (σ : L →+* L) fun i => fx σ _ (w377402 i)
  obtain ⟨v, w573381⟩ : ∃ v : Valuation L O.ValueGroup, ∀ a, v a = O.valuation (σ₂ a) := ⟨O.valuation.comap (σ₂ : L →+* L), fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[v436134 T] L, ∀ a, σ₂ (σ a) = σ₁ a := ⟨σ₁.trans σ₂.symm, fun a => σ₂.apply_symm_apply _⟩
  have le : ∀ a ∈ w377109 T, v a ≤ 1 := fun a h => (w573381 a).trans_le ((O.valuation_le_one_iff _).2 (w160371.1 (w246276 σ₂ a h) O w802905 w538570))
  have w269440 : ∀ (k : ℕ) (a : L), k ≠ 0 → k * a ∈ w455416 T → a ∈ w377109 T := fun k a w450000 h => by
    have := mul_mem (w058158 T (k : ℚ)⁻¹) (w727165 h)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 w450000)] at this
  have w687516 : ∀ k : ℕ, k ≠ 0 → v k = 1 := fun k w450000 => w780342 v (w628849 v k) (le _ (w058158 T (k : ℚ)⁻¹)) (by
    rw [Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 w450000), map_one])
  have w397484 : ∀ i, ξ i ∈ w377109 T := fun i => w269440 N _ D.mod.pos.ne' (D.mod.hs i).1
  have w450000 : (2 * N) ^ X ^ c ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero D.mod.pos.ne')
  have w714672 : ∀ a, w720778 l a → T 0 ^ X ^ c * G.U l a ∈ w377109 T ∧ T 0 ^ X ^ c * G.U' l a ∈ w377109 T := fun a h =>
    ⟨w269440 _ _ w450000 (by rw [← mul_assoc]; push_cast; exact (w020316 a h _ (.inr le_rfl)).1),
      w269440 _ _ w450000 (by rw [← mul_assoc]; push_cast; exact (w020316 a h _ (.inr le_rfl)).2)⟩
  have w : v (T 0 * w059768 T J) = 1 := (w573381 _).trans ((congrArg _ (fx _ _ (mul_mem (w377402 0) (w713358 (v436134 T) w377402 J)))).trans w179563)
  have w579066 := w780342 v (le _ (w113124 T 0)) (le _ (w713358 (w377109 T) (w113124 T) J)) w
  by_contra! H
  have lt : ∀ e : ℕ, ∀ a ∈ Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | w720778 l a} ∪ G.U' l '' {a | w720778 l a},
      T 0 ^ e * a ∈ w377109 T → v (σ a - a) < 1 := fun e a h b => by
    have := (le _ (sub_mem (w246276 σ _ b) b)).lt_of_ne fun x => H ⟨T 0 ^ e * a, mul_mem (pow_mem
      (IntermediateField.algebraMap_mem _ (⟨T 0, w377402 0⟩ : v436134 T)) e) (IntermediateField.subset_adjoin _ _ h)⟩ b (by
        rw [← h1, ← h2, ← hσ, ← map_sub, ← w573381]; exact x)
    rwa [map_mul, map_pow, fx σ _ (w377402 0), ← mul_sub, map_mul, map_pow, w579066, one_pow, one_mul] at this
  have w798017 : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, w747348, k, w583709⟩ := C.sep σ i e
    have x := lt 0 _ (.inl (.inl (.inl ⟨i, rfl⟩))) (mul_mem (pow_mem (w113124 T 0) 0) (w397484 i))
    exact x.ne (w780342 v x.le (le b w747348) (by rw [w583709, map_pow, w, one_pow]))
  have w067778 : Countable (v436134 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have w809109 : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (v436134 T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨s, hs⟩ := (aut G.j.fieldRange G.j.rangeRestrictFieldEquiv.symm.injective.countable).1
    (G.j.comp ((σ : L →+* L).comp G.j.rangeRestrictFieldEquiv.symm.toRingHom))
  replace hs : ∀ a, s (G.j a) = G.j (σ a) := fun a => (hs (G.j.rangeRestrictFieldEquiv a)).trans
    (congrArg (fun x => G.j (σ x)) (G.j.rangeRestrictFieldEquiv.symm_apply_apply a))
  obtain ⟨Q, q, u1, w780697⟩ : ∃ Q, w161086 Q ∧ (∀ c ∈ Q, v (ξ (I.u c)) = 1) ∧ ∀ c ∈ Q, v (ξ (I.u' c)) = 1 := by
    classical
    have ty := D.ty
    rcases t with ⟨Q, c₁⟩ | ⟨W, a, c₁⟩
    · have : ∀ (χ : Fin m) (y : w247873 g r M → Fin m), ξ χ * ∏ c ∈ Q, ξ (y c) = 1 → ∀ c ∈ Q, v (ξ (y c)) = 1 := fun χ y e c h =>
        w780342 v (le _ (w397484 _)) (le _ (mul_mem (w397484 χ) (prod_mem (t := Q.erase c) fun c _ => w397484 (y c)))) (by
          rw [mul_left_comm, Finset.mul_prod_erase Q (fun c => ξ (y c)) h, e, map_one])
      exact ⟨Q, ty.1, this _ _ ty.2.1, this _ _ ty.2.2.1⟩
    · obtain ⟨-, a0, -, -, e, -, r, ⟨Q, q, d⟩, -⟩ := ty
      obtain ⟨P, -, hP⟩ := D.div
      have z : v (ξ I.z) = 1 := w780342 v (le _ (w397484 _)) (le _ (w713358 (w377109 T) w397484 P)) (hP ▸ w579066)
      have : ∀ c ∈ Q, v (ξ (I.u c)) = 1 := fun c h => (pow_eq_one_iff_of_nonneg zero_le' a0.ne').1 (by
        have r := r c (Finset.disjoint_left.1 d h)
        rw [← map_pow, r.1, map_mul, map_pow, z, one_pow, one_mul]
        exact w780342 v (le _ (w397484 _)) (le _ (w397484 _)) ((congrArg v r.2).trans v.map_one))
      exact ⟨Q, q, this, fun c h => (congrArg v (e c)).trans (this c h)⟩
  obtain ⟨⟨a1, a2, a3, w560602, w531508, w142267⟩, ok⟩ := ok
  obtain ⟨w022064, w419095⟩ := ok l hl
  have w398046 : ∀ k, σ (G.ζ l k) = G.ζ l k := fun k => by
    have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.pos.ne'
    have n0 : 32 * l ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hl.pos.ne')
    have r : G.ζ l k ^ (32 * l ^ 2) = 1 := G.j.injective (by
      rw [map_pow, w022064, map_one, w977481, ← zpow_natCast, ← w994896.w228187, ← w994896.w158689 k]
      congr 1; push_cast; field_simp; ring)
    have r1 := w725485 v n0 r
    have w575353 : G.ζ l k ≠ 0 := fun e => by simp [e] at r1
    refine (div_eq_one_iff_eq w575353).1 (w233758 v (w687516 _ n0) (by rw [div_pow, ← map_pow, r, map_one, div_one]) ?_)
    rw [div_sub_one w575353, map_div₀, r1, div_one]
    exact lt 0 _ (.inl (.inl (.inr ⟨k, rfl⟩))) (mul_mem (pow_mem (w113124 T 0) 0) (w727165 (w617143 k)))
  have s1 : s (w642562.w882505 M) = w642562.w882505 M := w531508 ▸ (hs _).trans (congrArg G.j (w798017 _))
  have s2 : s (w977481 (2 * l) 1) = w977481 (2 * l) 1 := w022064 1 ▸ (hs _).trans (congrArg G.j (w398046 1))
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, h, rfl⟩) | ⟨a, h, rfl⟩
  exacts [w798017 i, w398046 k, w684837 v w606828 w187008 lw M0 hl w687516 G.j a1 a3 (fun a => (w419095 a).1) (fun c => (w142267 c).1) hs s1 s2 (fun _ => w798017 _)
      (fun _ => le _ (w397484 _)) q u1 (fun a h => lt _ _ (.inl (.inr ⟨a, h, rfl⟩)) (w714672 a h).1) a h,
    w684837 v w606828 w187008 lw M0 hl w687516 G.j a2 w560602 (fun a => (w419095 a).2) (fun c => (w142267 c).2) hs s1 s2 (fun _ => w798017 _)
      (fun _ => le _ (w397484 _)) q w780697 (fun a h => lt _ _ (.inr ⟨a, h, rfl⟩) (w714672 a h).2) a h]

end w228282.w954241

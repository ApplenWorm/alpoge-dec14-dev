import P.M70318

set_option autoImplicit false
noncomputable section
namespace w399838.w682172
open w581521 w581521.w260135 w581521.w260135.W Matrix Module w581521.L Filter
open w581521.Lie (Sub)

variable {n c₀ : ℕ} {L : w148367 n} {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
local notation3 "∀* "(...)", "r:(scoped p => Filter.Eventually p (hyperfilter ℕ : Filter ℕ)) => r
section
variable {q : (ℕ → ℂ) →+* K} {hs : Function.Surjective q} {hq : ∀ a b, q a = q b ↔ ∀* k, a k = b k}
  {O : ℕ → ValuationSubring ℂ} {β : ℕ → ℂ}
set_option maxHeartbeats 800000 in
include hs hq in
theorem w304660 (w093127 : w006804) {J} (w513829 : J ∈ w715738 L) {U : ℕ → w943200 n ℂ} (d : ∀ k, Loc L ι c₀ (O k) (β k) (U k)) (s : ∀ k, w761829 (d k))
    (hQ : ∀ r : ℚ, ∀* k, β k * r ∈ O k) : ∃ k, w055914 L (O k) (β k ^ (k + 1)) (U k) := by_contra fun h => by
  simp only [w055914, not_exists, not_forall] at h
  choose x x1 w838305 w862646 using h
  have hβ := fun k => (d k).w317477.1
  have z : ∀ k, β k ≠ 0 := fun k z => w862646 k fun i => by simp [z]
  have := charZero_of_injective_ringHom (q.comp (Pi.constRingHom ℕ ℂ)).injective
  have := v784864 hs
  replace hQ : ∀ r : ℚ, (r : K) ∈ ring hs hq hβ := fun r =>
    ⟨_, ⟨1, by simpa using hQ r⟩, map_ratCast (q.comp (Pi.constRingHom ℕ ℂ)) r⟩
  have := charZero_of_injective_ringHom ((IsLocalRing.residue _).comp ((Rat.castHom K).codRestrict _ hQ)).injective
  have s1 : ∀ {M : Type} [MulAction ℂ M] k j (a : M), β k • β k ^ j • a = β k ^ (j + 1) • a := fun k j a => by
    rw [pow_succ', mul_smul]
  refine (w389935 (hs := hs) (hq := hq) (hβ := hβ) (x := x)).not.2 (fun ⟨j, h⟩ => ?_) fun i => by_contra fun ht => ht ?_
  · obtain ⟨k, a, b⟩ := (h.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop j))).exists
    exact w862646 k fun i => w181628 hβ (Nat.le_succ_of_le b) (a i)
  choose 𝔱 t1 t2 w823203 using fun k => (d k).tor.2.2
  choose f f1 f2 using fun k => w377791 (S := {z ∈ (d k).Z | w873665 c₀ (ad L ℂ z)}) ⟨zero_mem _, by
    rw [w873665, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul]; simp [w611040]⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : w295602 n K →ₗ[K] Matrix ι ι K, ∀ y, ρ (u q y) = w338154 q fun k => (d k).ρ (y k) :=
    ⟨Fintype.linearCombination K fun p => w338154 q fun k => (d k).ρ (Pi.single p 1), fun y => (w921326 q y _).trans
      (congrArg _ (funext fun k => by simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']))⟩
  let g : (∀ k, (d k).Γ) →* GL (Fin n) K × GL ι K := .prod
    (MonoidHom.toHomUnits ⟨⟨fun γ => w338154 q fun k => (γ k).1.1, map_one (w338154 q)⟩, fun _ _ => map_mul (w338154 q) _ _⟩)
    (MonoidHom.toHomUnits ⟨⟨fun γ => w338154 q fun k => (γ k).1.2, map_one (w338154 q)⟩, fun _ _ => map_mul (w338154 q) _ _⟩)
  refine one_mul (u q x i) ▸ v054060 (hs := IsLocalRing.residue_surjective) w093127 w513829 hQ ht (c₀ := c₀) ⟨v512875 hs (d · |>.Z),
    v512875 hs (d · |>.𝔢), v512875 hs (d · |>.𝔰), fun χ => w338154 q fun k => (d k).e χ, ρ, g.range, ⟨⟨w609442 hq (d · |>.w720096.w833695.1),
      w609442 hq (d · |>.w720096.w833695.2.1), w609442 hq (d · |>.w720096.w833695.2.2.1), (w997937 (d · |>.w720096.w833695.2.2.2)).trans w104928.ge⟩,
      ?_, ?_, (w758929 hs).forall.2 fun a => ?_⟩, ⟨.map _ ⟨⟨fun χ => funext fun k => (d k).tor.1.idem χ, fun χ ψ e =>
        funext fun k => (d k).tor.1.ortho e⟩, funext fun k => (Finset.sum_apply k _ _).trans (d k).tor.1.complete⟩,
      fun χ => (congrArg (w853093 _) (one_smul K _)).mpr <| w590987.2 ⟨1, .of_forall fun k => (pow_one (β k)).symm ▸ (d k).tor.2.1 χ⟩, v512875 hs 𝔱,
      w997937 t1, ?_, ?_⟩, ⟨one_mem _, ?_⟩, ⟨?_, ?_⟩, ?_⟩ (show w038703 _ (fun γ : g.range => γ.1.2.1) (ρ '' v512875 hs U)
        from fun W => ?_) _ ⟨x, .of_forall x1, rfl⟩ ?_ i
  · rw [w104928, w104928]
    constructor <;> rintro _ ⟨a, p, rfl⟩
    exacts [(w597475 hq).2 (p.mono fun k => (d k).w720096.w067924.1 _), (w597475 hq).2 (p.mono fun k => (d k).w720096.w067924.2 _)]
  · rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, e⟩ := (p.mono fun k m => f2 k _ ((d k).w720096.int m)).choice
    rw [← (v102015 hq (x := ∑ i, (c · i) • (f · i))).2 (e.mono fun k a =>
      (Finset.sum_apply k _ fun i => (c · i) • (f · i)).trans a), map_sum]
    refine sum_mem fun i _ => map_smulₛₗ (u q) _ _ ▸ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨_, .of_forall fun k => (f1 k i).1, rfl⟩, (congrArg (w873665 c₀) (w691090 q (f · i))).mpr ?_⟩)
    exact (w570809 (w338154 q) (fun k => ad L ℂ (f k i)) (v116123 c₀)).trans ((congrArg (w338154 q) (funext fun k =>
      (w570809 (Pi.evalRingHom (fun _ => w427199 n ℂ) k) (fun k => ad L ℂ (f k i)) _).symm.trans (f1 k i).2)).trans (map_zero _))
  · rw [w104928, w104928, w597475 hq, w597475 hq]
    exact fun p => p.mono fun k => (d k).w720096.fx _
  · rintro _ ⟨a, p, rfl⟩ c
    exact ⟨a, ((w597475 hq).1 c).mp (p.mono fun k => t2 k _), rfl⟩
  · rw [w104928]
    rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, e⟩ := (p.mono fun k m => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (w823203 k _ m)).choice
    exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨u q c, (w921326 q c _).trans (((w378240 hq).2 e).trans (w691090 q a).symm)⟩
  · rintro _ ⟨y, p, rfl⟩ h
    choose a a1 a2 a3 using fun k => w814347 (O := O k) LinearMap.id (fun _ h => h) (d k).𝔢
      (dotProductBilin ℂ ℂ (y k) ∘ₗ (w825663 L ℂ).mulVecLin)
    obtain ⟨j, r⟩ := w058798.1 (w381776 q y a ▸ h _ ⟨a, .of_forall a1, rfl⟩ (w389935.2 ⟨0, .of_forall (by simpa using a2)⟩))
    exact (congrArg (w231743 _) (one_smul K _)).mpr <| w389935.2 ⟨j + 1, p.mp (r.mono fun k v w => s1 k j (y k) ▸ (d k).w317477.2 _
      (Submodule.smul_mem _ _ w) fun b m l => smul_dotProduct (β k ^ j) (y k) _ ▸ a3 k _ v b m l)⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, r, rfl⟩ e
    rw [hρ, hρ, w378240 hq] at e
    exact (v102015 hq).2 (e.mp (r.mp (p.mono fun k v w => (d k).rep.1 v w)))
  · rintro _ ⟨y, p, rfl⟩
    rw [one_smul, hρ]
    have v := fun j => p.mono fun k w => (d k).rep.2 _ (Submodule.smul_mem _ (β k ^ j) w)
    simp only [map_smul, s1] at v
    refine ⟨?_, fun h => (w389935.1 h).elim fun j r => w590987.2 ⟨j + 1, r.mp ((v j).mono fun k w => w.2.1)⟩, fun h => ?_⟩
    · rintro _ ⟨b, r, rfl⟩
      rw [Lie.w059037, w810997, hρ, hρ, ← map_mul, ← map_mul, ← map_sub, w378240 hq]
      exact r.mp (p.mono fun k w => ((d k).rep.2 _ w).1 _)
    choose A a1 a2 a3 using fun k => w814347 (O := O k) (κ := ι × ι) (LinearMap.pi fun p => entryLinearMap ℂ ℂ p.1 p.2)
      (fun _ h => Matrix.ext fun i j => congrFun h (i, j)) ((U k).map (d k).ρ)
      (traceLinearMap ι ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ ((d k).ρ (y k)))
    choose a a1 e using a1
    obtain rfl := funext e
    have := h _ ⟨a, .of_forall a1, rfl⟩
    rw [hρ, w050426] at this
    obtain ⟨j, r⟩ := w058798.1 (this (w590987.2 ⟨0, .of_forall fun k i j => mul_mem (pow_mem (hβ k) 0) (a2 k (i, j))⟩))
    exact w590987.2 ⟨j + 1, r.mp ((v j).mono fun k w r => w.2.2 fun b m l => by
      rw [smul_mul_assoc, trace_smul]; exact a3 k _ r _ ⟨b, m, rfl⟩ fun p => l p.1 p.2)⟩
  · rintro _ ⟨γ, rfl⟩
    have v := fun k => (d k).grp _ (γ k).2
    refine ⟨w590987.2 ⟨0, .of_forall (by simpa using fun k => (v k).1)⟩,
      w590987.2 ⟨0, .of_forall (by simpa using fun k => (v k).2.1)⟩, ?_⟩
    rintro _ ⟨y, p, rfl⟩
    change w338154 q _ *ᵥ _ ∈ _ ∧ (_ → w338154 q _ *ᵥ _ ∈ _) ∧ w338154 q _ * _ = ρ (w338154 q _ *ᵥ _) * w338154 q _
    rw [w310309, hρ, hρ, w104928, w110118 hq, w110118 hq, w110118 hq, ← map_mul, ← map_mul, w378240 hq, ← Ultrafilter.eventually_imp,
      ← eventually_and, ← eventually_and]
    exact p.mono fun k => (v k).2.2 _
  · obtain ⟨e, e1, e2⟩ := v609327 (ring hs hq (β := 1) fun k => one_mem (O k)) LinearMap.id (fun _ h => h) W
    obtain ⟨E, hE⟩ : ∃ E, w338154 q E = (of e)ᵀ := (hs.comp_left.comp_left (of e)ᵀ).elim fun E r =>
      ⟨fun k => of fun i j => E i j k, Matrix.ext (congrFun₂ r)⟩
    have v : ∀ w, w338154 q E *ᵥ w = ∑ p, w p • e p := fun w => hE ▸ (mulVec_transpose _ _).trans (vecMul_eq_sum _ _)
    have v1 := fun w => (v w).symm ▸ sum_mem fun p _ => W.smul_mem (w p) (e1 p).1
    have v2 := fun w m => (v w).trans (e2 w m).symm
    obtain ⟨_, w680519⟩ := (w590987 (hs := hs) (hq := hq) (β := 1) (hβ := fun k => one_mem (O k)) (X := E)).1
      (by rw [hE]; exact fun i j => (e1 j).2 i)
    simp only [Pi.one_apply, one_pow, one_smul] at w680519
    have k : ∀ X, (1 - w338154 q E) * w338154 q X * w338154 q E = w338154 q ((1 - E) * X * E) := fun X => by
      rw [map_mul, map_mul, map_sub, map_one]
    refine ⟨_, w590987.2 ⟨0, by simpa using w680519⟩, v1, v2, g.rangeRestrict_surjective.comp_left.forall.2 fun σ a => ?_⟩
    rintro _ ⟨_, ⟨y, p, rfl⟩, rfl⟩ l
    rw [hρ] at l ⊢
    obtain ⟨j, l⟩ := w590987.1 l
    rw [k]
    refine (w737156 z).2 fun j' => ?_
    filter_upwards [p, l, w680519, (w378240 hq (X := E * E)).1 ((map_mul _ _ _).trans (ext_iff_mulVec.2 fun w =>
      (mulVec_mulVec _ _ _).symm.trans (v2 _ (v1 w)))), w418405 (P := fun k (γ : (d k).Γ) => ∃ i,
        (1 - E k) * ((σ i k)⁻¹ * γ).1.2.1 * E k ∈ w942729 (O k) (pow_ne_zero (j + 1 + j') (z k)) ∧
        (1 - E k) * (γ⁻¹ * σ i k).1.2.1 * E k ∈ w942729 (O k) (pow_ne_zero (j + 1 + j') (z k))) fun γ => by
      obtain ⟨i, a⟩ := a (g.rangeRestrict γ)
      simp only [Function.comp, ← map_inv, ← map_mul] at a
      exact (((w737156 z).1 ((congrArg (w179820 _) (k fun k => (((σ i)⁻¹ * γ) k).1.2)).mp a.1) _).and ((w737156 z).1
        ((congrArg (w179820 _) (k fun k => ((γ⁻¹ * σ i) k).1.2)).mp a.2) _)).mono fun k a => ⟨i, a⟩] with k p l w680519 w221971 a i j₁
    have := s k _ _ _ w680519 w221971 (σ · k) a _ (Submodule.smul_mem _ _ p) (map_smul (d k).ρ _ _ ▸ l) i j₁
    rw [map_smul, s1, mul_smul_comm, smul_mul_assoc, pow_add _ _ j', Matrix.smul_apply, smul_eq_mul, map_mul, map_mul] at this
    exact lt_of_mul_lt_mul_left' this
  rintro _ ⟨a, p, rfl⟩ h
  exact w381776 q x a ▸ w058798.2 ((w389935.1 h).imp fun j r => r.mp (p.mono fun k v w => by
    simpa [mulVec_smul] using w838305 k _ (Submodule.smul_mem _ (β k ^ j) v) w))
end
theorem w485770 (w093127 : w006804) (w513829 : (w715738 L).Nonempty) : ∃ c : ℕ, ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), w761829 d →
    w055914 L O ((c.factorial * β) ^ c) U := by_contra fun h => by
  simp only [not_exists, not_forall] at h
  choose O β U d s h using fun k => h (k + 1)
  refine (w304660 (q := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)) (hs := Quotient.mk_surjective) (hq := fun _ _ => Germ.coe_eq)
    w093127 w513829.choose_spec (fun k => up (d k) (natCast_mem _ (k + 1).factorial)) (fun k => (s k).up _) fun r => Nat.hyperfilter_le_atTop
        ((eventually_ge_atTop r.den).mono fun k l => ?_)).elim h
  obtain ⟨m, e⟩ := Nat.dvd_factorial r.den_pos (Nat.le_succ_of_le l)
  rw [e, show ((r.den * m : ℕ) : ℂ) * β k * r = m * β k * r.num by
    rw [← Rat.cast_intCast r.num, ← Rat.mul_den_eq_num]; push_cast; ring]
  exact mul_mem (mul_mem (natCast_mem _ _) (d k).w317477.1) (intCast_mem _ _)

theorem w001338.mono {F G : ℕ → ℕ} (h : w001338 F) (l : F ≤ G) : w001338 G := fun n L ι _ _ c₀ R b h1 h2 h3 h4 w513829 =>
  (h n L ι c₀ R b h1 h2 h3 h4 w513829).imp fun _ p => ⟨p.1.trans (l R), p.2⟩
theorem w160363 (w093127 : w006804) (v2 : w399838.K.w486047) {F : ℕ → ℕ} (lF : id ≤ F) (w309973 : w775187 F) : w001338 (A 1 ∘ F) :=
    fun n L ι _ _ c₀ R b h1 h2 h3 h4 w513829 => by
  obtain ⟨c, h⟩ := w485770 (ι := ι) (c₀ := c₀) w093127 w513829
  refine ⟨_, le_rfl, fun O β U d s x p q i => by_contra fun t => t ?_⟩
  exact v2 _ _ O c (b.trans (lF R)) (w309973 n L ι c₀ R b h1 h2 h3 h4) (fun x y u u' a a' m => w332823.2 ((w332823.1 m).v791575
    ((O.valuation_le_one_iff _).1 a.le) ((O.valuation_le_one_iff _).1 a'.le))) (fun β _ y m => by
      obtain ⟨U, d, s, x, p, q, i, rfl : y = _⟩ := w332823.1 m
      exact h O β U _ s x p q i) β d.w317477.1 _ (w332823.2 ⟨U, d, fun _ z _ => w132496 _ (w880509 s) z t, x, p, q, i, rfl⟩)
theorem w053395 (k : ℕ) : id ≤ A k := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k
theorem w973498 (w093127 : w006804) (v2 : w399838.K.w486047) {F : ℕ → ℕ} (g : w265480 F) (w309973 : w775187 F) : w001338 (w733626 F) :=
  have lF : id ≤ F := (w053395 9).trans g.le
  (w160363 w093127 v2 lF w309973).mono fun R => ((w053395 8 _).trans (g.le (F R))).trans ((Function.id_le_iterate_of_id_le lF 97 _).trans_eq
    (Function.iterate_add_apply F 97 2 R).symm)

end w399838.w682172

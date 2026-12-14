import P.M21480

set_option autoImplicit false
noncomputable section
namespace w837530.w801339
open Matrix Complex w581521 w581521.L w175273 w175273.S w175273.w675311
open w810138 (w300491 v460876 Lie w467740 w040329 w499241 w217070 w478944 v886128 w814753)
open w228282 (w982834 co w457624 w419489 w228578 w521616)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m M : ℕ} {D : w194980 n} {μ₀ μ μ' : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} {Γ : Subgroup (w473129 n)}

theorem w755438 (f : w810138.w952054) {γ : w467740 g} {σ : w300491 g} (h : w217070 4 γ.1 1) (m : σ ∈ w499241 g) (k : w810138.v089970 γ.1 σ = σ) : γ = 1 := by
  have z : ∀ A ∈ (⊥ : Lie g), A = 0 := fun A => (LieSubalgebra.mem_bot _).1
  have b : w810138.w398963 (⊥ : Lie g) ≤ ⊥ := Submodule.span_le.2 (by rintro _ ⟨A, p, rfl⟩; simp [z A p])
  have w : w810138.v460018 ⊥ σ = {σ} := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨m, by simp⟩, fun x p => (f.w079153 g).2.1 p.1 m (sub_eq_zero.1 (b p.2))⟩
  have c := fun A => (f.w733202 g ⊥ σ γ ⟨⟨m, fun A p => by simp [z A p, w810138.w238469], fun A p => by simp [z A p, w810138.toR]⟩, fun _ _ => bot_le⟩
    (by rw [w, Set.image_singleton, k])).2 (.inl h) A fun A p => by simp [z A p]
  obtain ⟨t, ht⟩ := mem_range_scalar_iff_commute_single'.2 fun i j => (c (single i j 1)).symm
  have s : v886128 γ.1 * J _ ℚ * (v886128 γ.1)ᵀ = J _ ℚ := ((f.w586532 g).2.1 γ).1
  rw [c (J _ ℚ), show (v886128 γ.1)ᵀ = v886128 γ.1 by rw [← ht]; exact diagonal_transpose _] at s
  have s2 : v886128 (γ * γ).1 = v886128 (1 : w467740 g).1 := by
    have := congrArg (J _ ℚ * ·) s
    simp only [← mul_assoc, J_squared] at this
    rw [w119666, w241829]; simpa using this
  have w624511 : γ.1 ^ 2 = 1 := (sq _).trans (Matrix.map_injective Int.cast_injective s2)
  exact Subtype.ext (mulVec_injective (funext fun v =>
    (f.w471082 _ γ.1 v 2 h two_pos (by rw [w624511, one_mulVec])).trans (one_mulVec v).symm))
theorem w598952 (a : w481439) : w228282.v542856.v405338 := ⟨a.G.f.w586532, a.G.f.w524808, a.l.w057649, a.l.w051665, a.l.w176739, a.l.w751528⟩
theorem w774972 (a : w481439) {β : w467740 (g + r)} {T} (p : w419489 β) (h : w217070 4 (w228282.w769232 β.1) 1) (m : T ∈ w982834 g r) (k : w810138.v089970 β.1 T = T) :
    β = 1 := by
  have H := w598952 a
  obtain ⟨γ, b, c, d⟩ := H.v989340 p
  obtain rfl : γ = 1 := w755438 (σ := w228282.v918804 T) a.G.f (H.w603103 d ▸ h) m.2 ((H.w628050 d m).symm.trans (congrArg _ k))
  obtain ⟨σ, hσ, v, s, hs, rfl⟩ := H.rep m
  have hs' := hs.add (w228282.v542856.w601038 (H.w247196 (v886128 (1 : w467740 g).1) (w228282.v542856.w519884 b) d.w419095 v))
  rw [H.w672237 hσ v hs d, w228282.v834731] at k
  have w456038 := congrArg w228282.w340883 k
  have w475049 := congrArg w228282.w833695 k
  rw [H.w760713 hσ _ hs', H.w760713 hσ _ hs, w241829, show w810138.toR 1 = 1 from w568596, Matrix.one_mul, add_eq_left] at w456038
  rw [H.w335392 hσ _ hs', H.w335392 hσ _ hs, add_eq_left, w228282.v542856.v156606, w456038, (w755547 _).1, smul_zero, add_zero] at w475049
  refine Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) (d.eq.trans ?_))
  rw [show w228282.v542856.w519884 b = 0 from Matrix.ext fun i j => by simpa [w228282.w343542] using congrFun (congrFun w456038 i) j,
    show c = 0 from Matrix.ext fun i j => by simpa [w228282.w343542, w228282.v708981] using congrFun (congrFun w475049 i) j, w241829]
  exact ((a.l.w051665 g r).1 ℚ).2.1.trans w241829.symm
theorem w721007 (w283160 : w228282.w018871.w384032) {N : ℕ} (h : 0 < M) (d : N ∣ M) : w457624 g r M ≤ w457624 g r N :=
  let ⟨_, k⟩ := (w283160 g r 0 N).2 M h d
  Subgroup.closure_mono fun _ p => ⟨p.1, fun T t => (p.2 T t).imp fun s o => ⟨o.1, funext fun i =>
    (k _ i).trans ((congrFun o.2 _).trans (congrArg (s * ·) (k _ i).symm))⟩⟩
theorem w126577 {κ κ₁ κ₂ : Type} {x x' : κ₁ → ℂ} {y y' : κ₂ → ℂ} {p : κ → κ₁} {q : κ → κ₂} (s : ∀ i j, ∃ k, p k = i ∧ q k = j)
    {i j} (h : x' i ≠ 0) (h' : y' j ≠ 0) :
    w478944 (fun k => x (p k) * y (q k)) (fun k => x' (p k) * y' (q k)) ↔ w478944 x x' ∧ w478944 y y' := by
  constructor
  · rintro ⟨t, t0, e⟩
    have k : ∀ i j, x' i * y' j = t * (x i * y j) := fun i j => by obtain ⟨k, rfl, rfl⟩ := s i j; exact congrFun e k
    have o := right_ne_zero_of_mul ((k i j).symm.trans_ne (mul_ne_zero h h'))
    refine ⟨⟨_, div_ne_zero (mul_ne_zero t0 (right_ne_zero_of_mul o)) h', funext fun i => ?_⟩,
      _, div_ne_zero (mul_ne_zero t0 (left_ne_zero_of_mul o)) h, funext fun j => ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h', k]; ring
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h, mul_comm, k]; ring
  · rintro ⟨⟨t, a, rfl⟩, u, b, rfl⟩
    exact ⟨t * u, mul_ne_zero a b, funext fun k => mul_mul_mul_comm ..⟩
theorem v024928 (a : w481439) {𝒯 w942810} (b : w521616 g r M 𝒯) (l : w810138.w816164 g' M w942810) {s s'} {σ σ' : w300491 g'} (p : s ∈ w982834 g r) (p' : s' ∈ w982834 g r)
    (q : σ ∈ w499241 g') (q' : σ' ∈ w499241 g') : w478944 (co M (w228578 (g := g') (r := 0) s σ)) (co M (w228578 (g := g') (r := 0) s' σ')) ↔
      w478944 (co M s) (co M s') ∧ w478944 (w814753 M σ) (w814753 M σ') := by
  obtain ⟨w747348, w583709⟩ := a.b.hB1 g' 0
  obtain ⟨π₁, π₂, u, v⟩ := w583709 g r M
  have k : ∀ s ∈ w982834 g r, ∀ σ ∈ w499241 g', co M (w228578 (g := g') (r := 0) s σ) = fun k => co M s (π₁ k) * w814753 M σ (π₂ k).2 :=
    fun s p σ q => funext fun k => by
      rw [u s p σ (w563865.2 q)]
      generalize π₂ k = z
      obtain ⟨_ | o, i⟩ := z
      · exact congrArg _ ((w747348 σ (w563865.2 q)).2.2.2 M (none, i)).2
      · exact o.1.1.elim0
  obtain ⟨i, hi⟩ := (b.off s' p').2 none
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ((a.G.f.w524808 g' M _ l).2.2.2.1 σ' q')
  rw [k s p σ q, k s' p' σ' q']
  exact w126577 (fun i j => (v i (none, j) (.inr rfl)).imp fun k h => ⟨h.1, congrArg Prod.snd h.2⟩) hi hj
theorem w656128 : Eqv D.v906890 Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ :=
  exists_congr fun γ => and_congr_right fun _ => ⟨fun ⟨s, o, h⟩ => by
    rwa [show s = 0 from w967535 (w534748.w401648.1 o), w611040, add_zero, mul_one] at h,
    fun h => ⟨0, zero_mem _, by rwa [w611040, add_zero, mul_one]⟩⟩

variable (e : v200799 D μ₀ r B 𝔲)
def w141995 (M : ℕ) (Λ : Subgroup (w473129 B.D.n)) : Subgroup (w473129 n) where
  carrier := {γ | ∃ β ∈ w457624 g r M, ∃ δ ∈ Λ, v667774 e (v886128 β.1) (w430843 δ) (w430843 γ)}
  mul_mem' := fun ⟨β, p, δ, q, h⟩ ⟨β', p', δ', q', h'⟩ => ⟨_, mul_mem p p', _, mul_mem q q', by
    rw [w119666, show w430843 _ = _ from w283727 _ _, show w430843 _ = _ from w283727 _ _]; exact h.mul h'⟩
  one_mem' := ⟨_, one_mem _, _, one_mem _, by rw [w241829, show w430843 _ = _ from w533388, show w430843 _ = _ from w533388]; exact w839619 e⟩
  inv_mem' := fun ⟨β, p, δ, q, h⟩ => ⟨_, inv_mem p, _, inv_mem q, h.v308409 (w798973 β).2 (w002485 δ).2 (w002485 _).1⟩
variable (a : w481439)
include a
theorem v498322 (lv : F.w249175) {𝒯 Λ s t} (b : w521616 g r M 𝒯) (p : e.v854328 M Γ) (i : v185394 D μ₀ Γ s) (j : w399838.v185394 B.D.L B.D.y₀ Λ t) :
    v185394 D μ₀ (w141995 e M Λ) (s * t) := by
  classical
  have : ∀ t : w473129 B.D.n, ∃ u : w473129 n, ∀ γ, ∀ β ∈ w457624 g r M, ∀ δ, t⁻¹ * δ ∈ Λ → v667774 e (v886128 β.1) (w430843 δ) (w430843 γ) → u⁻¹ * γ ∈ w141995 e M Λ :=
    fun t => by
      by_contra! h
      obtain ⟨u, β, p, δ, d, R, -⟩ := h 1
      obtain ⟨γ, β', p', δ', d', R', k⟩ := h u
      refine k ⟨_, mul_mem (inv_mem p) p', δ⁻¹ * δ', by simpa [mul_assoc] using mul_mem (inv_mem d) d', ?_⟩
      rw [w119666, show w430843 _ = _ from w283727 _ _, show w430843 _ = _ from w283727 _ _]
      exact (R.v308409 (w798973 _).2 (w002485 _).2 (w002485 _).1).mul R'
  choose u hu using this
  obtain ⟨-, T, c, h⟩ := i
  obtain ⟨j, T', c', h'⟩ := j
  refine ⟨fun γ ⟨β, s, δ, t, R⟩ => R.v905798 a ((b.mem _).1 s).1 (j _ t) ((b.mem _).1 (inv_mem s)).1 (j _ (inv_mem t)),
    Finset.image₂ (fun s t => s * u t) T T', (Finset.card_image₂_le ..).trans (Nat.mul_le_mul c c'), fun γ o => ?_⟩
  obtain ⟨x, x1, w838305⟩ := h γ o
  obtain ⟨β, s, δ, d, R⟩ := p.2.1 _ w838305
  obtain ⟨y, w223984, y2⟩ := h' δ (((lv _ M).1 δ).1 d).1
  exact ⟨_, Finset.mem_image₂_of_mem x1 w223984, by rw [_root_.mul_inv_rev, mul_assoc]; exact hu y _ β s δ y2 R⟩
include e in
theorem w121311 {𝒯 β} (b : w521616 g r M 𝒯) (d : 2 ∣ M) (s : β ∈ w457624 g r M) : w217070 4 (w228282.w769232 β.1) 1 := fun i j =>
  (b.w602365 β s).1.elim (fun h => (Int.natCast_dvd_natCast.2 (Nat.mul_dvd_mul_left 2 d)).trans (h i j)) fun h => by
    obtain ⟨F, hF, -⟩ := w439204 e a
    obtain rfl := h.1
    simpa using congrFun (congrFun hF i) i
theorem v182749 {c : w174642.v748001 B.D.L B.D.y₀ g' m} {τ 𝒯} (w384715 : w399838.B.w925012 c τ) (pt : w174642.w188430) (b : w521616 (g + g') (r + 0) M 𝒯) (h₀ : μ₀ ∈ w715738 D)
    (i : ∀ γ ∈ Γ, ∀ μ ∈ v202846 D μ₀, γ.1.map Int.cast *ᵥ μ ∈ v202846 D μ₀) (sep : ∀ μ ∈ v202846 D μ₀, ∀ μ' ∈ v202846 D μ₀,
      w478944 (co M (v458770 e τ μ)) (co M (v458770 e τ μ')) ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ) :
    w271790 D μ₀ Γ (w982834 (g + g') (r + 0)) (co M) (w228282.w018871.w014075 M) (v458770 e τ) := by
  have w470490 : Set.MapsTo (v458770 e τ) (v202846 D μ₀) (w982834 _ _) := fun μ h => (w449027 e a w384715 h).1
  have s1 : ∀ W ⊆ v202846 D μ₀, v609327 (w982834 _ _) (co M) (v458770 e τ) W = w810138.w059429 (w457624 _ _ M) (v458770 e τ '' W) := fun W w => Set.ext fun T =>
    ⟨fun ⟨p, μ, q, k⟩ => let ⟨β, o, k⟩ := b.sep _ (w470490 (w q)) _ p k; ⟨β, o, _, ⟨μ, q, rfl⟩, k⟩, by
      rintro ⟨β, o, _, ⟨μ, q, rfl⟩, rfl⟩
      obtain ⟨w802905, w538570⟩ := (b.mem β).1 o
      exact ⟨(w598952 a).w688049 w802905 (w470490 (w q)), μ, q, w538570 _ (w470490 (w q))⟩⟩
  have s2 : ∀ W ⊆ v202846 D μ₀, v609327 (w982834 _ _) (co M) (v458770 e τ) (w228282.v954721 (Eqv D.v906890 Γ) W) = w810138.w059429 (w457624 _ _ M) (v458770 e τ '' W) := fun W w =>
    (Set.ext fun T => and_congr_right fun _ => ⟨fun ⟨μ', ⟨μ, q, k⟩, t, t0, t1⟩ => by
      obtain ⟨γ, o, rfl⟩ := w656128.1 k
      obtain ⟨s, s0, s1⟩ := (sep μ (w q) _ (i γ o μ (w q))).2 ⟨γ, o, rfl⟩
      exact ⟨μ, q, t * s, mul_ne_zero t0 s0, by rw [t1, s1, smul_smul]⟩,
      fun ⟨μ, q, t⟩ => ⟨μ, ⟨μ, q, w656128.2 ⟨1, one_mem _, by simp⟩⟩, t⟩⟩).trans (s1 W w)
  refine ⟨w470490, sep, ?_, ?_⟩
  · rintro _ ⟨U, u, -, ⟨μ, q⟩, rfl⟩
    obtain ⟨k, k'⟩ := w373349 e (U := U) u a w384715 pt q
    exact ⟨_, _, k, w330205 _, (s2 _ fun _ h => h.1).trans (congrArg _ k'.symm)⟩
  · rintro _ z ⟨𝔩, T, p, u, rfl⟩
    obtain ⟨t1, t2⟩ := top e a w384715 pt (mem_connectedComponentIn h₀)
    rw [s1 _ le_rfl, ← t2] at z
    obtain ⟨w431854, T', x, -, y, w⟩ := w228282.v542856.U.w947202.w995028 ⟨w598952 a, a.G.f.w079153, a.G.f.w613409, a.G.f.w978231, a.G.f.w888149, a.l.w556812, a.l.w207139, a.l.w717386,
      a.l.w447628, a.l.w966735, a.b.hB1⟩ b p u t1 (w330205 _) z
    obtain ⟨U, u, ne, k⟩ := v037707 e a w384715 pt x (y.trans t2.le)
    exact ⟨_, ⟨U, u, bot_le, ne, rfl⟩, w.trans ((congrArg _ k).trans (s2 _ fun _ h => h.1).symm)⟩
end w837530.w801339

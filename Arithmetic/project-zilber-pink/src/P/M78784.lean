import P.M13985

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open Matrix Complex w810138 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))}

theorem w708926 {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : F.v556251 X 𝓕 = F.v556251 X 𝓕') (w060384 : Set A → Prop) :
    F.dim X 𝓕 = F.dim X 𝓕' ∧ (F.w755641 X 𝓕 w060384 → F.w755641 X 𝓕' w060384) ∧ (F.w485932 X 𝓕 w060384 → F.w485932 X 𝓕' w060384) := by
  have a : F.w989219 X 𝓕 = F.w989219 X 𝓕' := by unfold F.w989219; rw [h]
  have b : F.dim X 𝓕 = F.dim X 𝓕' := by unfold F.dim F.v043199; rw [a]
  refine ⟨b, ?_, ?_⟩
  · unfold F.w755641; rw [a]; exact id
  · unfold F.w485932 F.w061664 F.w316019; rw [a, b]; exact id

theorem w986044 (H : v405338) (w841755 : w521616 g r M 𝒯) {γ : w467740 (g + r)} (p : w419489 γ) {W} (h : F.v556251 (w982834 g r) (F.w357546 (co M)) W) :
    F.v556251 (w982834 g r) (F.w357546 (co M)) {T ∈ w982834 g r | v089970 γ.1 T ∈ W} := by
  obtain ⟨e, e0, w097175⟩ := w841755.mono
  obtain ⟨π, ζ, -, -, k⟩ := w097175 γ p
  refine w749296 (fun T t => H.w688049 p t) (fun x => ζ (x.1, (π x.1).symm x.2)) (fun x => (x.1, (π x.1).symm x.2))
    (fun T t => ?_) h
  obtain ⟨s, s1, s2⟩ := k T t
  refine ⟨s, fun z => pow_ne_zero e (H.w783438 p t) (by rw [← s1, z, zero_pow (by omega)]), funext fun x => ?_⟩
  simpa [mul_assoc] using s2 (x.1, (π x.1).symm x.2)

theorem w094136 (H : v405338) (w747348 : w971503) (w841755 : w521616 g r M 𝒯) (hM : 0 < M) {N : ℕ} (w269440 : N ∣ M) {γ : w467740 (g + r)} (p : w419489 γ)
    {W} (h : F.v556251 (w982834 g r) (F.w357546 (co M)) W) :
    F.v556251 (w982834 g r) (F.w357546 fun T => co M (v081207 (N : ℚ)⁻¹ T)) {T ∈ w982834 g r | v081207 (N : ℚ)⁻¹ (v089970 γ.1 T) ∈ W} := by
  obtain ⟨γ₀, b, κ, d⟩ := H.v989340 p
  obtain ⟨δ, e⟩ := H.w758238 γ₀ (0 : w772616 g r ℤ) (c := 0) isSymm_zero fun i j => ⟨0, by simp [w519884]⟩
  obtain ⟨L, rfl⟩ := w269440
  have n0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_right hM).ne'
  have w702372 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_left hM).ne'
  have w136914 : ∀ (o : w570889 r) j, ∃ n : ℤ, v821038 o j = n := fun o j => by
    rcases o with _ | o
    · exact ⟨0, rfl⟩
    · simp only [v821038, Option.elim]; split_ifs
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩]
  choose m hm using w136914
  have w784294 : ∀ o, (w343542 ((N : ℚ)⁻¹ • w519884 b) *ᵥ fun j => (v821038 o j : ℝ)) =
      fun i => ((L * (b *ᵥ m o) i : ℤ) : ℝ) / (N * L : ℕ) := fun o => by
    funext i
    simp only [Matrix.mulVec, dotProduct, hm, w343542, w519884, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  choose π ζ hπ using fun x : w247873 g r (N * L) => w285835 hM (fun i => L * (b *ᵥ m x.1) i) x.2
  have w419095 := fun v => w601038 (H.w247196 1 ((N : ℚ)⁻¹ • w519884 b) (d.w419095.smul ((N : ℚ)⁻¹ * (N : ℚ)⁻¹)) v)
  have t1 : toR (1 : v460876 g ℚ) = 1 := by simp [toR]
  have c1 := w749296 (a := fun T => v749107 (v918804 T) (w340883 T + w343542 ((N : ℚ)⁻¹ • w519884 b))
    (w833695 T + v708981 (v156606 1 ((N : ℚ)⁻¹ • w519884 b) (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ) (w340883 T))))
    (fun T t => H.v509008 t.2 _ (((H.w894543 g r).1 T t).2.1.add (w419095 _)))
    (fun x => ζ x * w532367 (v665522 x.1) (v708981 (w343542 (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ)))) (fun x => (x.1, π x)) (fun T t => by
      obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
      rw [H.w405555 hτ v hs, H.w760713 hτ v hs, H.w335392 hτ v hs]
      have u := hs.add (w419095 v)
      refine ⟨1, one_ne_zero, funext fun x => ?_⟩
      rw [one_smul, w210605 w747348 (H.v509008 hτ _ u), w210605 w747348 t, H.w405555 hτ v hs, H.w760713 hτ v hs, H.w335392 hτ v hs,
        H.w405555 hτ _ u, H.w760713 hτ _ u, H.w335392 hτ _ u, v156606, t1, Matrix.one_mul, v708981, Matrix.map_add _ ofReal_add,
        w366231, w366231, ← v708981, ← v708981, w731670, Matrix.add_mulVec, w784294]
      linear_combination (w532367 (v665522 x.1) s * w532367 (v665522 x.1) (v708981 (w343542 (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ)))) * hπ x τ _) h
  convert v105279 (σ := v081207 (N : ℚ)⁻¹) (fun T t => (H.w772522 _ t).1) (w986044 H w841755 e.w462907 c1) using 1
  refine Set.ext fun T => and_congr_right fun t => ?_
  have a1 := (H.w772522 (N : ℚ)⁻¹ t).1
  simp only [Set.mem_ofPred_eq, a1, H.w688049 e.w462907 a1, true_and]
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
  have z : ∀ v : w772616 g r ℝ, v708981 (v156606 (v886128 γ₀.1) (w519884 0) 0 v) = 0 ∧ w343542 (w519884 (0 : w772616 g r ℤ)) = 0 := fun v => by
    simp [v156606, w601501, w343542, w519884, v708981]
  have a2 := w047994.w893910 H.w079641 γ₀ hτ
  rw [H.w958305 _ d hτ v hs, w163957, H.w672237 hτ _ (hs.smul _) e, (z _).1, (z v).2, add_zero, add_zero,
    H.w405555 a2 _ (hs.smul _), H.w760713 a2 _ (hs.smul _), H.w335392 a2 _ (hs.smul _), v156606, v156606, t1, Matrix.one_mul]

theorem w101385 (H : v405338) (w841755 : w521616 g r M 𝒯) {σ : w300491 (g + r) → w300491 (g + r)} {D} (m : ∀ T ∈ D, σ T ∈ w982834 g r) :
    up (w982834 g r) (co M) σ D = w059429 (w457624 g r M) (σ '' D) := by
  ext T; constructor
  · rintro ⟨t, p, hp, e⟩
    obtain ⟨γ, a, b⟩ := w841755.sep _ (m p hp) T t e
    exact ⟨γ, a, _, ⟨p, hp, rfl⟩, b⟩
  · rintro ⟨γ, a, _, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨H.w688049 ((w841755.mem γ).1 a).1 (m p hp), p, hp, ((w841755.mem γ).1 a).2 _ (m p hp)⟩
theorem w929683 (H : v405338) (w743280 : w008834) (pu : w116636) (t : ℚ) {𝔥 : Lie (g + r)} {T} (a : w668408 𝔥 T) :
    ∃ w643958, w668408 w643958 (v081207 t T) ∧ v081207 t '' v460018 𝔥 T = v460018 w643958 (v081207 t T) := by
  obtain ⟨x, y, -, -, z⟩ := (pu g r r (t • 1)).1 T a.1
  obtain ⟨-, le, ad, -⟩ := (w743280 g r).2.2 T a.1
  obtain ⟨n, e, -⟩ := z 𝔥 (ad 𝔥 a).1
  rw [(H.w772522 t a.1).2.2.2.1, Set.image_congr fun T' (h : T' ∈ v460018 𝔥 T) => (H.w772522 t h.1).2.2.2.1]
  refine ⟨_, ⟨x, n.2.1, Submodule.span_mono (Set.image_mono ?_) ((w743280 g r).2.2 _ x).1.2.2⟩, e⟩
  rw [y]
  exact LieSubalgebra.lieSpan_mono fun A ⟨c, a', v, S, h, k⟩ => ⟨c, a', v, S, le 𝔥 a.2.2 h, k⟩
theorem w132677 (H : v405338) (w599009 : w997614) (w399601 : w573018) {γ : w467740 (g + r)} (p : w419489 γ) {𝔥 : Lie (g + r)} {T} (a : w668408 𝔥 T) :
    ∃ w643958, w668408 w643958 (v089970 γ.1 T) ∧ v089970 γ.1 '' v460018 𝔥 T = v460018 w643958 (v089970 γ.1 T) := by
  obtain ⟨w643958, j⟩ := (w599009 _ _ (H.w836139 γ)).1 𝔥
  obtain ⟨-, x, y, -⟩ := ((w399601 g r _ ((H.w066881 g r).2.2.1 γ p).1).2.2.2 𝔥 w643958 j).2.2 T a.1
  rw [show v089970 γ.1 = w913766 (v886128 γ.1) from funext (w411693 _)]
  exact ⟨w643958, x a, y⟩

theorem w685956 (w085608 : w952054) (m1 : w819929) (w066881 : w867821) (w894543 : w907858) (w258653 : w781981) (w743280 : w008834) (w399601 : w573018) (pu : w116636) (tr : w925875)
    (w747348 : w971503) (go : w101002) (hb : w701186) (w097175 : w228282.v824674) (mu' : w559053) (w914363 : w665054) (al : w289549) (w959335 : w588623) : w479949 := by
  intro z g r Γ hΓ
  have H : v405338 := ⟨w085608.w586532, w085608.w524808, m1, w066881, w894543, w258653⟩
  obtain ⟨N, w314287, hN⟩ := hΓ.2
  obtain ⟨M₀, p₀, h⟩ := (((go g).v873474 (mu' g)).v873474 (al g)).v873474 (z g)
  have hM := Nat.mul_pos p₀ w314287
  have w269440 : N ∣ M₀ * N := Dvd.intro_left M₀ rfl
  obtain ⟨⟨⟨⟨c, 𝒯, G⟩, mu'⟩, al⟩, z⟩ := h _ hM (Dvd.intro N rfl)
  generalize M₀ * N = M at *
  have s0 : ∀ S ∈ (⊥ : Sub r), S.IsSymm := fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
  obtain ⟨D⟩ := mu' r ⊥ s0
  have w841755 := hb g r M c 𝒯 G
  obtain ⟨⟨w942810, md'⟩, -⟩ := w097175 g r M c 𝒯 G
  obtain ⟨sp, w293545⟩ := al r ⊥ D
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
  have w674330 := w985158 (g := g) (r := r) (inv_mul_cancel₀ n)
  have w399631 := w985158 (g := g) (r := r) (mul_inv_cancel₀ n)
  have w942729 := fun t T (h : T ∈ w982834 g r) => (H.w772522 t h).1
  have u0 : ∀ 𝔥 : Lie (g + r), v482476 g ⊥ ≤ 𝔥 := fun 𝔥 => LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp)
  obtain ⟨e1, e2, w447797⟩ := w708926 (X := w982834 g r) (𝓕 := D.w357546) (𝓕' := F.w357546 (co M)) (funext fun W => propext (by
    have := ((w914363 g r M c 𝒯 G ⊥ D).2.1 ⊤).2.1 W
    rw [Subfield.coe_top] at this
    refine this.trans (and_iff_left_of_imp fun cl T t => ?_)
    rw [(((w743280 g r).2.2 T (w042137 cl t)).2.2.2.2.2 ⊥ s0).2.2.2]
    rintro _ ⟨S, h, rfl⟩
    obtain rfl : S = 0 := by simpa [w821985] using h
    simpa [v394629] using t)) D.w060384
  have w384715 : ∀ δ ∈ w457624 g r M, ∃ γ ∈ Γ, ∀ T ∈ w982834 g r, v081207 (N : ℚ)⁻¹ (v089970 γ.1 T) = v089970 δ.1 (v081207 (N : ℚ)⁻¹ T) := by
    have k : ∀ δ : w467740 (g + r), w419489 δ → w217070 (2 * M) (w769232 δ.1) 1 →
        ∃ γ ∈ Γ, ∀ T ∈ w982834 g r, v081207 (N : ℚ)⁻¹ (v089970 γ.1 T) = v089970 δ.1 (v081207 (N : ℚ)⁻¹ T) := fun δ p h => by
      obtain ⟨γ₀, b, κ, d⟩ := H.v989340 p
      obtain ⟨γ, e, k⟩ := H.lift N d
      exact ⟨γ, hN γ e.w462907 (k (w047994.w628060 (w269440.mul_left 2) (H.w603103 d ▸ h))), fun T t => H.v796793 w314287 d e t⟩
    intro δ hδ
    rcases (w841755.w602365 δ hδ).1 with h | ⟨rfl, h⟩
    · exact k δ ((w841755.mem δ).1 hδ).1 h
    · let m : w467740 (g + 0) := ⟨-1, SymplecticGroup.neg_mem (Submonoid.one_mem _)⟩
      obtain ⟨γ, x, y⟩ := k (m * δ) (fun j => j.elim0) fun i j => by
        have e : (w769232 (m * δ).1 - 1) i j = -(w769232 δ.1 - -1) i j := by
          simp [m, w769232]; ring
        rw [e]; exact (h i j).neg_right
      refine ⟨γ, x, fun T t => ?_⟩
      rw [y T t, H.w939312 (fun j => j.elim0) (fun j => j.elim0) (w942729 _ T t), w411693 m.1,
        show v886128 m.1 = -1 by rw [← w047994.w545080, ← w047994.w347149]]
      exact ((H.w079641 _).2.2.1 _).2
  have w379032 : ∃ S : Set (w467740 (g + r)), S.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ S, γ' ∈ Γ ∧
      γ'⁻¹ * γ ∈ v062926 H fun T => co M (v081207 (N : ℚ)⁻¹ T) := by
    obtain ⟨S, w427920, w460362⟩ := v302180 (g := g) (r := r) (N * N) (Nat.mul_pos w314287 w314287) w419489
    obtain ⟨S', rp'⟩ := w841755.fin
    have : ∀ δ : w467740 (g + r), ∃ γ : w467740 (g + r), w419489 δ → w419489 γ ∧
        ∀ T ∈ w982834 g r, v081207 (N : ℚ)⁻¹ (v089970 γ.1 T) = v089970 δ.1 (v081207 (N : ℚ)⁻¹ T) := fun δ => by
      by_cases p : w419489 δ
      · obtain ⟨γ₀, b, κ, d⟩ := H.v989340 p
        obtain ⟨γ, e, -⟩ := H.lift N d
        exact ⟨γ, fun _ => ⟨e.w462907, fun T t => H.v796793 w314287 d e t⟩⟩
      · exact ⟨1, fun q => absurd q p⟩
    choose u hu using this
    refine w884984 (w427920.image2 (fun a b => a * u b) S'.finite_toSet) fun γ m => ?_
    obtain ⟨γ', a, b, d, -⟩ := w460362 γ (hΓ.1 γ m)
    have w855738 := w419489.mul (w419489.v308409 b) (hΓ.1 γ m)
    obtain ⟨δ, p, k⟩ := H.drop w314287 w855738 d
    obtain ⟨δ', x, y, w⟩ := (rp' δ p).2
    refine ⟨_, Set.mem_image2_of_mem a x, ?_⟩
    rw [_root_.mul_inv_rev, mul_assoc]
    refine ⟨w419489.mul (w419489.v308409 (hu δ' y).1) w855738, fun T t => ?_⟩
    have t1 := H.w688049 (w419489.v308409 (hu δ' y).1) (H.w688049 w855738 t)
    have := (hu δ' y).2 _ t1
    rw [(H.w860305 (hu δ' y).1 (H.w688049 w855738 t)).1, k T t] at this
    have q := ((w841755.mem _).1 w).2 _ (w942729 (N : ℚ)⁻¹ T t)
    rwa [H.w939312 p (w419489.v308409 y) (w942729 _ T t), this, (H.w860305 y (w942729 _ _ t1)).2, ← H.w939312 w855738 (w419489.v308409 (hu δ' y).1) t] at q
  obtain ⟨e, e0, w574703⟩ := wt H w085608.w075484 G.w441847 (θ := fun T => co M (v081207 (N : ℚ)⁻¹ T)) fun T t x => by
    rw [w521492 w747348 (w942729 _ T t), (H.w772522 _ t).2.1]
  have s1 : ∀ S', D.w060384 S' ↔ ∃ Y ∈ {Y | ∃ 𝔥 T, w668408 𝔥 T ∧ Y = v460018 𝔥 T}, S' = up (w982834 g r) (co M) (v081207 (N : ℚ)⁻¹) Y := by
    intro S'
    constructor
    · rintro ⟨𝔥, T, a, -, rfl⟩
      obtain ⟨w643958, x, y⟩ := w929683 H w743280 pu N a
      refine ⟨_, ⟨w643958, _, x, rfl⟩, ?_⟩
      rw [w101385 H w841755 fun T t => w942729 _ T t.1, ← y, Set.image_image]
      simp only [w674330, Set.image_id']
    · rintro ⟨_, ⟨𝔥, T, a, rfl⟩, rfl⟩
      obtain ⟨w643958, x, y⟩ := w929683 H w743280 pu (N : ℚ)⁻¹ a
      exact ⟨w643958, _, x, u0 _, by rw [w101385 H w841755 fun T t => w942729 _ T t.1, y]⟩
  obtain ⟨τ, hτ⟩ := (w085608.w079153 g).2.2.2
  obtain ⟨𝔭, -, hp⟩ := (w743280 g r).2.1
  obtain ⟨p1, p2, w042049⟩ := hp _ (H.v509008 hτ 0 isSymm_zero)
  refine fin w085608.w398042 w085608.w146935 w085608.w177008 w085608.w816270 tr (a := fun γ : w467740 (g + r) => v089970 γ.1) (Γ := Γ) (σ := v081207 (N : ℚ)⁻¹)
    (w085608.w602140 _ _ _ _ _ md').1 (e2 (w085608.w913482 _ _ _ _ _ _ _ _ _ D.model sp).1) (w447797 fun V h => z r ⊥ D V h trivial) md'.ne
    (w942729 _) ((s1 _).2 ⟨_, ⟨𝔭, _, p1, p2.symm⟩, rfl⟩) ?_
    (fun T t => ⟨w047994.v834731 H.w079641 T, fun γ a => ⟨H.w688049 (hΓ.1 γ a) t, fun δ b => H.w939312 (hΓ.1 γ a) (hΓ.1 δ b) t⟩⟩)
    (fun _ _ _ => Iff.rfl) (fun γ a W h => w094136 H w747348 w841755 hM w269440 (hΓ.1 γ a) h)
    (w379032.imp fun S h => ⟨h.1, fun γ a => (h.2 γ a).imp fun _ b => ⟨b.1, b.2.1, b.2.2.2⟩⟩) (fun p a q b h => ?_) ?_ ?_
    {Y | ∃ 𝔥 T, w668408 𝔥 T ∧ Y = v460018 𝔥 T} ?_ (fun S => ⟨?_, ?_⟩) fun S' _ => s1 S'
  · have := w293545 𝔭 _ p1 (u0 _)
    rw [finrank_bot, add_zero, p2, w042049, e1] at this
    rw [w101385 H w841755 (w942729 _), ← this]
    congr 2
    exact Set.Subset.antisymm (by rintro _ ⟨T, t, rfl⟩; exact w942729 _ T t) fun T t => ⟨_, w942729 N T t, w674330 T⟩
  · obtain ⟨δ, x, y⟩ := w841755.sep _ (w942729 _ p a) _ (w942729 _ q b) h
    obtain ⟨γ, u, w⟩ := w384715 δ x
    exact ⟨γ, u, by rw [← w399631 q, y, ← w p a, w399631]⟩
  · rintro _ ⟨k, s, f, hf, rfl⟩
    have w136914 : v601406 Γ k (∑ μ ∈ s, f μ) := fun γ a T t => by
      simp only [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ m => (hf μ m).inv γ a T t
    refine ⟨?_, fun γ a T t h => by rw [w136914 γ a T t, h, mul_zero]⟩
    have w := w508862 w520105 (d := 0) (w220141 (Q := Set.univ) (LinearMap.funLeft ℂ ℂ (v081207 N))
      (fun μ _ f h => (h.v081207 H N).v460018 trivial)
      (Submodule.sum_mem _ fun μ m => (w988544 H G hΓ (hf μ m)).v460018 trivial)) e
    generalize ∑ μ ∈ s, f μ = F at w136914 w
    have := v105279 (σ := v081207 (N : ℚ)⁻¹) (w942729 _) (w857241 w747348 w959335 G w841755 w fun T t T' t' s hs => by
      obtain ⟨δ, x, rfl⟩ := w841755.sep T t T' t' ⟨s, fun z => md'.ne T' t' (by rw [hs, z, zero_smul]), hs⟩
      obtain ⟨γ, u, y⟩ := w384715 δ x
      have w223984 := y _ (w942729 N T t)
      rw [w674330] at w223984
      have := w574703 γ (hΓ.1 γ u) (fun T t => by rw [y T t]; exact ((w841755.mem δ).1 x).2 _ (w942729 _ T t)) _ (w942729 N T t) s
        (by rw [w223984, w674330, hs])
      change F _ ^ e = _ * F _ ^ e
      rw [← w223984, w399631, w136914 γ u _ (w942729 N T t), mul_pow, ← pow_mul, mul_comm k, pow_mul, ← this, ← pow_mul]
      congr 2; ring)
    convert this using 1
    refine Set.ext fun T => and_congr_right fun t => ?_
    simp [w942729 _ T t, w399631, e0.ne']
  · rintro _ ⟨k, P, hP, -, rfl⟩
    have w := w508862 w734788 (d := 0) (w438585 w734788 (d := 0) (x := fun T => co M (v081207 (N : ℚ)⁻¹ T))
      (fun x => ((w157521 H w747348 G w841755 x).v081207 H _).v460018 (w644674 _ _)) hP) (2 * e)
    rw [mul_one, mul_assoc] at w
    obtain ⟨j, F, a, b, d⟩ := w023310 H G.w441847 hΓ.1 w379032 w734788 (d := 0) w fun γ m T t => by
      obtain ⟨s, -, hs⟩ : w478944 (co M (v081207 (N : ℚ)⁻¹ T)) (co M (v081207 (N : ℚ)⁻¹ (v089970 γ.1 T))) := m.2 T t
      have := w047994.w835049 hP (RingHom.id ℂ) s (co M (v081207 (N : ℚ)⁻¹ T))
      change eval _ P ^ _ = _ * eval _ P ^ _
      rw [pow_mul _ e, ← w574703 γ m.1 m.2 T t s hs, hs, ← pow_mul, mul_comm _ k, pow_mul s, ← mul_pow]
      exact congrArg (· ^ _) this
    obtain ⟨s, u, x, rfl⟩ := split H hΓ.1 a (fun μ h => h.1) b
    exact ⟨_, ⟨_, s, u, fun μ m => (x μ m).2.1.v489398 H w085608.w519032 G.w441847 (x μ m).1 (x μ m).2.2, rfl⟩,
      fun T t => (d T t).trans (by simp [e0.ne'])⟩
  · rintro _ ⟨𝔥, T, a, rfl⟩
    exact ⟨fun _ h => h.1, fun γ m => let ⟨w643958, x, y⟩ := w132677 H w085608.w888149 w399601 (hΓ.1 γ m) a; ⟨w643958, _, x, y⟩⟩
  · rintro ⟨𝔥, ⟨T, t⟩, rfl⟩
    obtain ⟨-, -, x, -, y, -⟩ := (w743280 g r).2.2 T t.1
    obtain ⟨w643958, a, b⟩ := y 𝔥 t
    exact ⟨_, ⟨w643958, T, a, rfl⟩, by rw [(x w643958 a).2, b]⟩
  · rintro ⟨_, ⟨𝔥, T, a, rfl⟩, rfl⟩
    have := (((w743280 g r).2.2 T a.1).2.2.1 𝔥 a).2
    exact ⟨𝔥, ⟨T, this ▸ ⟨a.1, by rw [sub_self]; exact zero_mem _⟩⟩, by rw [this]⟩

end w228282.v542856

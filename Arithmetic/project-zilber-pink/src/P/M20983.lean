import P.M74948
import P.M49571

set_option autoImplicit false
noncomputable section
namespace w228282.w205746
open Matrix Complex NumberField w810138 w810138.w645496
open w228282.w642562 (w902915 w886607)
open w230523 (w707904 w277309)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def w379601 {R : Type} [CommRing R] (c : R) (A : v460876 (g + r) R) : Prop :=
  ∀ j i, A (.inr (Fin.natAdd g j)) i = if .inr (Fin.natAdd g j) = i then c else 0
theorem w379601.mul {R : Type} [CommRing R] {c d : R} {A B : v460876 (g + r) R} (a : w379601 c A) (b : w379601 d B) : w379601 (c * d) (A * B) :=
  fun j i => by simp only [mul_apply, a j, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, b j, mul_ite,
    mul_zero]
theorem w379601.map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {c : R} {A : v460876 (g + r) R} (a : w379601 c A) :
    w379601 (f c) (f.mapMatrix A) := fun j i => (congrArg f (a j i)).trans (by rw [apply_ite f, map_zero])
theorem w340304 {c : ℚ} {A : v460876 (g + r) ℤ} (a : w379601 c (w277309 A)) : w379601 c.num A := fun j i =>
  (congrArg Rat.num (a j i)).trans (apply_ite Rat.num _ _ _)
theorem w809633 {σ} {T T' : w300491 (g + r)} {u} (mk : w219914 σ T T' u) (N : ℕ) : w379601 1 (u N) := fun j i => by
  rw [mk.row, Pi.single_apply]
  exact if_congr eq_comm rfl rfl
def w027418 (g r : ℕ) : Submodule ℚ (v460876 (g + r) ℚ) where
  carrier := {A | ∃ c, w379601 c A}
  zero_mem' := ⟨0, fun _ _ => (ite_self _).symm⟩
  add_mem' := fun ⟨c, a⟩ ⟨d, b⟩ => ⟨c + d, fun j i => by rw [Matrix.add_apply, a, b, ite_add_ite, add_zero]⟩
  smul_mem' := fun t _ ⟨c, a⟩ => ⟨t * c, fun j i => by rw [Matrix.smul_apply, a, smul_eq_mul, mul_ite, mul_zero]⟩

theorem w377120 {R : Type} [CommRing R] (A : v460876 (g + r) R) (j : Fin r) :
    (Aᵀ * J _ R) *ᵥ low R g j = A (.inr (Fin.natAdd g j)) := by
  ext i
  simp [low, J, mul_apply, one_apply]

theorem w286658 {R : Type} [CommRing R] {A B : v460876 (g + r) R} (h : Bᵀ * J _ R = J _ R * A) (c : R) :
    (∀ j, A *ᵥ low R g j = c • low R g j) ↔ w379601 c B := forall_congr' fun j => by
  rw [← funext_iff, show (fun i => if .inr (Fin.natAdd g j) = i then c else 0) = (c • 1 : v460876 (g + r) R) (.inr (Fin.natAdd g j)) from
    funext fun i => by simp [one_apply], ← w377120 B, ← w377120 (c • 1), h, transpose_smul, transpose_one, smul_one_mul,
    smul_mulVec, ← mulVec_mulVec, ← mulVec_smul]
  refine ⟨congrArg _, fun h => ?_⟩
  simpa [← mul_assoc, J_squared, neg_mulVec, mulVec_smul] using congrArg (J _ R *ᵥ ·) h

theorem w350752 {R : Type} [CommRing R] {A B : v460876 (g + r) R} {c d : R} (hA : ∀ j, A *ᵥ low R g j = c • low R g j)
    (hB : w379601 d B) : w769232 (A * B) = w769232 A * w769232 B := by
  have ne : ∀ (i : Fin g) (j : Fin r), Fin.castAdd r i ≠ Fin.natAdd g j := fun i j h => by
    have := congrArg Fin.val h
    simp at this
    omega
  ext a b
  have : ∀ j, A (Sum.map (Fin.castAdd r) (Fin.castAdd r) a) (.inl (Fin.natAdd g j)) = 0 := fun j => by
    have := congrFun (hA j) (Sum.map (Fin.castAdd r) (Fin.castAdd r) a)
    rcases a with a | a <;> simpa [low, ne] using this
  rcases b with b | b <;> simp [w769232, mul_apply, Fin.sum_univ_add, this, hB _, (ne _ _).symm]

theorem w563739 {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] {U V a ω : Matrix n n R} {k : ℤ}
    (hω : ω * ω = -1) (hk : Uᵀ * ω * U = k • ω) (hV : V * U = 1) (ha : aᵀ * ω + ω * a = 0) :
    (k • V)ᵀ * ω = ω * U ∧ (U * a * V)ᵀ * ω + ω * (U * a * V) = 0 := by
  have hU := mul_eq_one_comm.1 hV
  have e1 : (k • V)ᵀ * ω = ω * U := by
    rw [transpose_smul, smul_mul_assoc, ← mul_smul_comm, ← hk, mul_assoc, ← mul_assoc, ← transpose_mul, hU, transpose_one, one_mul]
  have e2 : Uᵀ * ω = k • ω * V := by rw [← hk, mul_assoc, hU, mul_one]
  refine ⟨e1, ?_⟩
  rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, e2, ← mul_assoc ω, ← mul_assoc ω, ← e1, transpose_smul]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, ← smul_add, ← mul_add]
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ha, zero_mul, mul_zero, smul_zero]

theorem w670338 {G : ℕ} {u u' : ℕ → v460876 G ℤ} {𝔩 w431854 : Lie G} (h : ∀ N, 0 < N → w217070 N (u' N * u N) 1)
    (hc : v743419 u (v512875 𝔩) (v512875 w431854)) : Module.finrank ℚ 𝔩 ≤ Module.finrank ℚ w431854 := by
  have h1 := w205267.1 (h 2 two_pos)
  rw [map_mul, map_one] at h1
  have h2 := mul_eq_one_comm.1 h1
  rw [← Nat.pow_le_pow_iff_right one_lt_two, ← w645496.T.w757357 two_pos, ← w645496.T.w757357 two_pos]
  exact Nat.card_le_card_of_injective (fun x => ⟨w293067 2 (u 2) * x * w293067 2 (u' 2), by
      obtain ⟨_, ⟨A, hA⟩, rfl⟩ := x
      obtain ⟨B, hB, e⟩ := hc 2 two_pos A hA
      refine ⟨⟨B, hB⟩, show w293067 2 B = w293067 2 (u 2) * w293067 2 A * w293067 2 (u' 2) from ?_⟩
      rw [← map_mul, w205267.1 e, map_mul, mul_assoc, h2, mul_one]⟩) fun x y e => Subtype.ext (by
    have := congrArg (fun z => w293067 2 (u' 2) * z.1 * w293067 2 (u 2)) e
    simpa only [← mul_assoc, h1, one_mul, mul_assoc _ (w293067 2 (u' 2)) (w293067 2 (u 2)), mul_one] using this)

def w074251 (τ : w300491 g) : Submodule ℚ (v460876 g ℚ) := Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (v512875 (w810138.v804134 τ)))

theorem w098007 {G L : ℕ} {W : Submodule ℚ (v460876 G ℚ)} {x y : v460876 G ℤ} (h : w277309 y ∈ W) (e : w293067 L x = w293067 L y) {t : v460876 G ℚ}
    (ht : t = w277309 x) : ∃ w ∈ W, ∃ z, t = w + w277309 ((L : ℤ) • z) := by
  obtain ⟨z, rfl⟩ := w230523.w343131.1 (w205267.2 e)
  exact ⟨_, h, z, ht.trans (w230523.w199386 _ _)⟩

theorem w647163 {R : Type} [Ring R] {U V A Y Z W : R} (w674330 : V * U = 1) (w399631 : U * V = 1) (c0 : V * Z = Y * V)
    (c1 : U * (A * Y - Y * A) = W * U) : U * A * V * Z - Z * (U * A * V) = W := by
  linear_combination (norm := noncomm_ring) U * A * c0 + w399631 * (Z * U * A * V) - U * c0 * (U * A * V) -
    U * Y * w674330 * (A * V) + c1 * V + W * w399631

theorem w914903 {R : Type} [Ring R] {U V A B B' ψ : R} {m : ℤ} (w399631 : U * V = 1) (c1 : U * B = B' * U)
    (c2 : U * (m • A - B) = ψ * U) : m • (U * (A * V)) = B' + ψ := by
  rw [← mul_one (B' + ψ), ← w399631, ← mul_assoc (B' + ψ), add_mul, ← c1, ← c2, ← mul_add, add_sub_cancel, mul_smul_comm,
    smul_mul_assoc, mul_assoc]

theorem w677132 {σ} {T T' : w300491 (g + r)} {u} (mk : w219914 σ T T' u) {L : ℕ} (h : 0 < L) {V A : v460876 (g + r) ℤ}
    (w674330 : w293067 L V * w293067 L (u L) = 1) (sp : w238469 (v886128 A)) : ∃ k : ℤ, (k • w293067 L V)ᵀ * J _ _ = J _ _ * w293067 L (u L) ∧
      w293067 L ((u L * A * V)ᵀ * J _ ℤ + J _ ℤ * (u L * A * V)) = w293067 L 0 := by
  have w680848 : Aᵀ * J _ ℤ + J _ ℤ * A = 0 := w645496.T.w423111 (by
    rw [w645496.T.w415556, w645496.T.w231131, w645496.T.w231131, w645496.T.w851439]
    exact sp.trans (map_zero w230523.w129769).symm)
  obtain ⟨k, -, hk⟩ := mk.mul L h
  have j : w293067 L (J (Fin (g + r)) ℤ) = J _ _ := Matrix.map_J _ _
  have t : ∀ y : v460876 (g + r) ℤ, w293067 L yᵀ = (w293067 L y)ᵀ := fun _ => rfl
  have := congrArg (w293067 L) w680848
  simp only [w205267, map_mul, map_zsmul, map_add, map_zero, j, t] at hk this ⊢
  exact ⟨k, w563739 (J_squared _ _) hk w674330 this⟩

theorem w750535 {σ} {T T' : w300491 (g + r)} {u} (mk : w219914 σ T T' u) {L : ℕ} (h : 0 < L) {V A : v460876 (g + r) ℤ}
    (w674330 : w293067 L V * w293067 L (u L) = 1) (hV : w379601 1 V) (p : w155687 (v886128 A)) {d : ℤ} (hA : w379601 d A) :
    w293067 L (w769232 (u L)) * w293067 L (w769232 V) = 1 ∧ w293067 L (w769232 (u L * A * V)) = w293067 L (w769232 (u L)) * (w293067 L (w769232 A) * w293067 L (w769232 V)) := by
  obtain ⟨k, s1, -⟩ := w677132 mk h w674330 p.1
  obtain ⟨-, c, hc⟩ := p
  have r' := hV.map (Int.castRingHom (ZMod L))
  have lo := (w286658 s1 k).2 fun j i => (congrArg (k • ·) (r' j i)).trans (by split_ifs <;> simp)
  refine ⟨(w350752 lo r').symm.trans ((congrArg w769232 (mul_eq_one_comm.1 w674330)).trans
    (submatrix_one _ ((Fin.castAdd_injective _ _).sumMap (Fin.castAdd_injective _ _)))), ?_⟩
  rw [← map_mul, mul_assoc, show w769232 A * w769232 V = w769232 (A * V) from w645496.T.w423111 ((w645496.T.w231131 _ _).trans
    ((congrArg w769232 (w645496.T.w231131 _ _)).trans (w350752 hc (hV.map (Int.castRingHom ℚ)))).symm)]
  exact (congrArg w769232 (map_mul (w293067 L) _ _)).trans (w350752 lo ((hA.mul hV).map (Int.castRingHom (ZMod L))))

theorem w284988 (f : Frame) {σ} {τ τ' : w300491 g} {u} (mk : w180751 σ τ τ' u) {𝔩 w431854} (hl : v212767 𝔩 τ) (hl' : v212767 w431854 τ')
    {a : v460876 g ℤ} (h : ∃ b ∈ 𝔩, v886128 a - b ∈ w707904 (-w040329 τ)) : ∃ m : ℕ, 0 < m ∧ ∀ L, 0 < L → ∃ y, w277309 y ∈ w431854.toSubmodule ⊔ w074251 τ' ∧
      ∀ V, w293067 L (u L) * V = 1 → (m : ℤ) • (w293067 L (u L) * (w293067 L a * V)) = w293067 L y := by
  obtain ⟨b, hb, en⟩ := h
  obtain ⟨m, B, m0, hB⟩ := w230523.w542386 b
  obtain ⟨𝔨, t, w032096, -, -, le, -⟩ := (f.w850027 g σ _ _ _ mk).2 𝔩 hl.1
  have kl := ((f.w590891 g 𝔨 _).2 t).2.2 w431854 _ hl'.1.1 (hl'.2.2 ▸ fun x hx => ⟨hx.1, w645496.T.w627527 (le hl.2.1) hx.2⟩)
  obtain ⟨⟨w, -, w507647⟩, a3⟩ := f.w820179 g σ _ _ _ mk
  obtain ⟨φ, w265582, w162877⟩ := a3 (v886128 ((m : ℤ) • a - B)) (by
    rw [w645496.T.w660840, w645496.T.w475960, show v886128 B = _ from hB.symm, Int.cast_natCast, ← smul_sub, w645496.T.w310661,
      mul_smul_comm, smul_mul_assoc]
    exact congrArg _ (neg_injective ((neg_mul _ _).symm.trans (en.trans (mul_neg _ _)))))
  obtain ⟨ψ, rfl, hψ⟩ := w805287 mk.w555095 w507647 w265582
  refine ⟨m, m0, fun L w763331 => ?_⟩
  obtain ⟨B', h1, c1⟩ := w032096 L w763331 B (show w277309 B ∈ 𝔩 from hB ▸ 𝔩.smul_mem _ hb)
  have c2 := hψ L w763331
  simp only [w205267, map_mul, map_sub, map_zsmul] at c1 c2
  refine ⟨B' + ψ, ?_, fun V hV => (w914903 hV c1 c2).trans (map_add _ _ _).symm⟩
  rw [w230523.w199386]
  exact Submodule.add_mem_sup (kl h1) ((w768367 f mk.tgt _).1 ((neg_mul _ _).trans ((congrArg _ w162877).trans (mul_neg _ _).symm)))

theorem w780198 (x : Ext) {σ} {T T' : w300491 (g + r)} {u} (mk : w219914 σ T T' u) {𝔲 : Sub r} (w419095 : w886607 𝔲) :
    v743419 u (v512875 (w902915 𝔲 T)) (v512875 (w902915 𝔲 T')) := by
  obtain ⟨u', mk', w136914⟩ := ((x.w670872.2.1 g r).1 σ T T' u mk).1
  obtain ⟨𝔩, hl⟩ := (w344072 x.fr g _ mk.pure.src).2.2.1
  obtain ⟨w431854, hl'⟩ := (w344072 x.fr g _ mk.pure.tgt).2.2.1
  replace w136914 : ∀ L, 0 < L → w293067 L (u' L) * w293067 L (u L) = 1 := fun L h => by
    simpa only [map_mul, map_one] using w205267.1 (w136914 L h)
  intro N w314287 A hA
  obtain ⟨p, co, en⟩ := (w765809 x mk.src w419095 hl _).1 hA
  obtain ⟨d, row⟩ : ∃ d, w379601 d A := p.2.elim fun c hc => ⟨_, w340304 ((w286658 (A := -w277309 A)
    ((eq_neg_of_add_eq_zero_left p.1).trans (mul_neg _ _).symm) (-c)).1 fun j => by
      rw [neg_mulVec, neg_smul]; exact congrArg _ (hc j))⟩
  obtain ⟨e, e0, H⟩ := approx (fun L => u L * A * u' L) (v512875 (w902915 𝔲 T')) fun y H => by
    have w609610 : w238469 y := H _ (LinearMap.mulRight ℚ (J _ ℚ) ∘ₗ (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap +
      LinearMap.mulLeft ℚ (J _ ℚ)) ⊥ 1 one_pos fun L w763331 => w098007 (map_zero w230523.w129769)
        (w677132 mk w763331 (w136914 L w763331) p.1).choose_spec.2 (by
          clear * -
          rw [w230523.w199386, w230523.w418333 _ (J _ ℤ), w230523.w418333 (J _ ℤ), show w277309 (J _ ℤ) = _ from w645496.T.w851439, Nat.cast_one, one_smul]
          rfl)
    refine (w765809 x mk.tgt w419095 hl' y).2 ⟨w609610, ?_⟩ (fun Y hY => ?_) ?_
    · obtain ⟨c, hc⟩ := H _ LinearMap.id (w027418 g r) 1 one_pos fun L w763331 => w098007 (L := L) (W := w027418 g r)
        ⟨_, (((w809633 mk L).mul row).mul (w809633 mk' L)).map (Int.castRingHom ℚ)⟩ rfl (one_smul ℚ _)
      exact ⟨-c, fun j => neg_injective (by
        rw [← neg_mulVec, neg_smul, neg_neg]
        exact (w286658 ((eq_neg_of_add_eq_zero_left w609610).trans (mul_neg _ _).symm) c).2 hc j)⟩
    · obtain ⟨m, Z, m0, w512847⟩ := w230523.w542386 Y
      refine H _ (LinearMap.mulRight ℚ Y - LinearMap.mulLeft ℚ Y) (w240665 𝔲 T').toSubmodule m m0 fun L w763331 => ?_
      clear H
      obtain ⟨Y₀, h0, c0⟩ := (x.w670872.2.2 g r _ _ _ _ 𝔲 mk' w419095).2 L w763331 Z (Set.mem_of_eq_of_mem w512847.symm
        ⟨(w240665 𝔲 T').smul_mem _ hY.1, Submodule.smul_mem _ (m : ℚ) hY.2⟩)
      obtain ⟨W, h1, c1⟩ := (x.w670872.2.2 g r _ _ _ _ 𝔲 mk w419095).2 L w763331 (A * Y₀ - Y₀ * A) (by
        rw [w645496.T.w660840, w645496.T.w231131, w645496.T.w231131]; exact co _ h0)
      refine w098007 (x := u L * A * u' L * Z - Z * (u L * A * u' L)) h1.1 ?_ ?_
      · simp only [w205267, map_mul, map_sub] at c0 c1 ⊢
        exact w647163 (w136914 L w763331) (mul_eq_one_comm.1 (w136914 L w763331)) c0 c1
      · clear * - w512847
        change _ = v886128 _
        rw [w645496.T.w660840, w645496.T.w231131 _ Z, w645496.T.w231131 Z, show v886128 Z = _ from w512847.symm, mul_smul_comm, smul_mul_assoc,
          ← smul_sub]
        rfl
    · obtain ⟨m, m0, h⟩ := w284988 x.fr mk.pure hl hl' (a := w769232 A) en
      obtain ⟨b', hb', a, ha, e⟩ := Submodule.mem_sup.1 (H _ ⟨⟨w769232, fun _ _ => rfl⟩, fun _ _ => rfl⟩
        (w431854.toSubmodule ⊔ w074251 (v918804 T')) m m0 fun L w763331 => (h L w763331).elim fun y h =>
          have q := w750535 mk w763331 (w136914 L w763331) (w809633 mk' L) p row
          w098007 (x := (m : ℤ) • w769232 (u L * A * u' L)) h.1 ((map_zsmul _ _ _).trans ((congrArg _ q.2).trans (h.2 _ q.1)))
            (w645496.T.w475960 m _).symm)
      exact ⟨b', hb', Set.mem_of_eq_of_mem (sub_eq_iff_eq_add'.2 e.symm) ((w768367 x.fr mk.pure.tgt a).2 ha)⟩
  obtain ⟨y, hy, c1⟩ := H N w314287
  refine ⟨y, hy, w205267.2 ?_⟩
  have d := dvd_mul_left N e
  rw [map_mul, map_mul, ← w205267.1 c1, map_mul, map_mul, ← w205267.1 (mk.w555095 N _ (by positivity) d),
    ← w205267.1 (mk'.w555095 N _ (by positivity) d), mul_assoc _ (w293067 N (u' N)), w136914 N w314287, mul_one]

theorem w442039 : w418072 := fun x _ g r σ T T' u 𝔲 mk w419095 => by
  obtain ⟨u', mk', w136914⟩ := ((x.w670872.2.1 g r).1 σ T T' u mk).1
  obtain ⟨u'', -, w037855⟩ := ((x.w670872.2.1 g r).1 _ _ _ _ mk').1
  exact ⟨(w670338 w136914 (w780198 x mk w419095)).antisymm (w670338 w037855 (w780198 x mk' w419095)), w780198 x mk w419095⟩

end w228282.w205746

import P.M52665
import P.M95820
import P.M13423

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.Z.v080436
open Matrix w581521.w063846 w581521.H w581521.L w581521.w234091
open w810138 (w478944)
open w810138.F (v343061)
variable {n M q : ℕ} {D : w063846} {α β δ S : w427199 D.n ℚ} {γ : w473129 D.n} {x y : w295602 D.n ℝ}

abbrev w622489 (n : ℕ) : w427199 n ℤ →+* w427199 n ℚ := (Int.castRingHom ℚ).mapMatrix
abbrev w935529 (n : ℕ) : Subring (w427199 n ℚ) := (w622489 n).range
theorem w342742 : Function.Injective (w622489 n) := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective
theorem w670186 {A B : w427199 n ℤ} : w217210 M A B ↔ ∃ S ∈ w935529 n, w622489 n A = w622489 n B + M • S := by
  refine ⟨fun h => ?_, fun ⟨_, ⟨S, s⟩, e⟩ i j => ?_⟩
  · choose S hS using h
    have : A = B + M • of S := Matrix.ext fun i j => (eq_add_of_sub_eq' (hS i j)).trans (congrArg _ (nsmul_eq_mul _ _).symm)
    exact ⟨_, ⟨of S, rfl⟩, by rw [this, map_add, map_nsmul]⟩
  · obtain rfl : A = B + M • S := w342742 (by rw [e, map_add, map_nsmul, s])
    exact ⟨S i j, by rw [add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩
theorem w863114 {A : w427199 n ℚ} (h : ∀ i j, (A i j).den ∣ q) : q • A ∈ w935529 n := by
  choose c hc using h
  refine ⟨of fun i j => (A i j).num * c i j, Matrix.ext fun i j => ?_⟩
  change (((A i j).num * c i j : ℤ) : ℚ) = q • A i j
  rw [nsmul_eq_mul, hc i j]
  push_cast
  rw [← Rat.den_mul_eq_num]; ring
theorem w377220 {A : w427199 n ℚ} (p : 0 < q) (h : q • A ∈ w935529 n) (i j) : (A i j).den ∣ q := by
  obtain ⟨B, e⟩ := h
  have : A i j = Rat.divInt (B i j) q := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (Nat.cast_ne_zero.2 p.ne'), mul_comm, ← nsmul_eq_mul]
    exact (congrFun₂ e i j).symm
  rw [this]
  exact Int.natCast_dvd_natCast.1 (Rat.den_dvd _ _)
theorem w772506 {A B : w427199 n ℚ} (p : 0 < q) (h : q • A = q • B) : A = B :=
  (v745273 p).1 (by rwa [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul])
theorem w823828 (h : D.v463352 D α) : IsUnit α.det := Ne.isUnit fun z =>
  ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (w984431 h).1.2)).ne_zero
    (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))
theorem w971319 (u : IsUnit α.det) (h : w954675 D.L α) (m : ∀ y ∈ D.X, w343542 α *ᵥ y ∈ D.X) : D.v463352 D α :=
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 u)).trans (Fintype.card_fin _), rfl, h, m⟩
theorem w873907 (α β : w427199 D.n ℚ) (y : w295602 D.n ℝ) : v481252 D (α * β) y = v481252 D α (v481252 D β y) :=
  (congrArg (· *ᵥ y) (w932100 α β)).trans (mulVec_mulVec _ _ _).symm
theorem w129485 (y : w295602 D.n ℝ) : v481252 D 1 y = y := (congrArg (· *ᵥ y) w261683).trans (one_mulVec y)
theorem w555126 (γ : w473129 D.n) : w343542 (w430843 γ) = w656176 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w442933 (γ : w473129 D.n) (y : w295602 D.n ℝ) : v481252 D (w430843 γ) y = v089970 γ y := congrArg (· *ᵥ y) (w555126 γ)
theorem w430380 (h : D.v463352 D α) (m : y ∈ D.X) : v481252 D α y ∈ D.X := h.2.2.2 y m
theorem w597340 : D.v463352 D 1 := w971319 (by simp) (fun x => by simp) fun y m => Set.mem_of_eq_of_mem (w129485 y) m
theorem w846888 (h : D.v463352 D α) (h' : D.v463352 D β) : D.v463352 D (α * β) :=
  w971319 (by rw [det_mul]; exact (w823828 h).mul (w823828 h')) (w954675.mul h.2.2.1 h'.2.2.1) fun y m => by
    change v481252 D _ y ∈ _
    rw [w873907]; exact w430380 h (w430380 h' m)
theorem w886663 (h : D.v463352 D α) : D.v463352 D α⁻¹ :=
  w971319 (isUnit_nonsing_inv_det _ (w823828 h)) (w954675.v308409 h.2.2.1 (mul_nonsing_inv _ (w823828 h))) fun y m => by
    obtain ⟨z, a, rfl⟩ := (w984431 h).2 m
    change v481252 D _ (v481252 D α z) ∈ _
    rwa [← w873907, nonsing_inv_mul _ (w823828 h), w129485]
theorem w973862 (h : D.v463352 D α) : αᵀ * w825663 D.L ℚ * α = w825663 D.L ℚ := w954675.w825663 h.2.2.1 (mul_nonsing_inv _ (w823828 h))
theorem w728312 (h : D.v463352 D δ) (s : S ∈ w935529 D.n) (e : δ = 1 + M • S) : ∃ γ ∈ D.w499190 M, w430843 γ = δ := by
  obtain ⟨B, rfl⟩ : δ ∈ w935529 D.n := by rw [e]; exact add_mem (one_mem _) (nsmul_mem s _)
  have k := congrArg det (w973862 h)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (w084195 D.mem), ← RingHom.map_det, ← map_mul] at k
  have k' : B.det * B.det = 1 := Int.cast_injective (α := ℚ) (k.trans Int.cast_one.symm)
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det B).2 ⟨⟨_, _, k', k'⟩, rfl⟩
  have mp : ∀ y : w295602 D.n ℤ, w622489 _ (ad D.L ℤ y) = ad D.L ℚ (w684624 y) := fun y =>
    Matrix.ext fun _ _ => by simp [ad, w684624, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => w342742 ?_, ?_⟩, w670186.2 ⟨S, s, by rwa [map_one]⟩⟩, rfl⟩
  · rw [map_mul, map_mul, mp, mp, w680328]
    exact h.2.2.1 _
  · rw [← funext (w442933 γ)]
    exact (Set.image_subset_iff.2 h.2.2.2).antisymm (w984431 h).2
theorem w287438 (h : γ ∈ D.w499190 M) : D.v463352 D (w430843 γ) := (w229411 D M).2 γ (((w229411 D M).1 γ).1 h).1
theorem w751940 (h : γ ∈ D.w499190 M) : w217210 M γ.1 1 := (((w229411 D M).1 γ).1 h).2
theorem w784756 {N : ℕ} (h : γ ∈ D.w499190 N) (c : w217210 M γ.1 1) : γ ∈ D.w499190 M :=
  Subgroup.subset_closure ⟨(((w229411 D N).1 γ).1 h).1, c⟩
theorem w308752 (h : γ ∈ D.w499190 M) (m : y ∈ D.X) : v089970 γ y ∈ D.X := w442933 γ y ▸ w430380 (w287438 h) m
theorem w894007 {A : w427199 n ℤ} (h : w217210 M A 1) : ∃ S ∈ w935529 n, w622489 n A = 1 + M • S := by simpa only [map_one] using w670186.1 h
theorem w358394 (h : D.v463352 D α) (a : q • α ∈ w935529 D.n) (a' : q • α⁻¹ ∈ w935529 D.n) (d : 3 * q ^ 2 ∣ M) {A : w427199 D.n ℤ} (c : w217210 M A 1) :
    ∃ S ∈ w935529 D.n, α * w622489 _ A * α⁻¹ = 1 + 3 • S := by
  obtain ⟨S, s, e⟩ := w894007 c
  obtain ⟨k, rfl⟩ := d
  refine ⟨_, nsmul_mem (mul_mem (mul_mem a s) a') k, ?_⟩
  rw [e, mul_add, add_mul, mul_one, mul_nonsing_inv _ (w823828 h)]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 2
  ring

theorem w706403 : w240745 := fun D q q0 => by
  obtain ⟨d, A, -, d0, hA, -⟩ := w106430 (w825663 D.L ℚ)⁻¹ (w825663 D.L ℚ)⁻¹
  have w828684 := Nat.mul_pos d0 q0
  have w456038 : ∀ α, w802580 D q α → (d * q) • α ∈ w935529 D.n ∧ (d * q) • α⁻¹ ∈ w935529 D.n := fun α h => by
    obtain ⟨B, e⟩ := w863114 h.2
    refine ⟨by rw [mul_smul]; exact nsmul_mem (w863114 h.2) d, A * Bᵀ * w825663 D.L ℤ, ?_⟩
    rw [map_mul, map_mul, show w622489 _ A = d • (w825663 D.L ℚ)⁻¹ from hA.trans (Nat.cast_smul_eq_nsmul _ _ _),
      show w622489 _ Bᵀ = (q • α)ᵀ from congrArg transpose e, show w622489 _ (w825663 D.L ℤ) = w825663 D.L ℚ from rfl,
      inv_eq_left_inv (A := α) (B := (w825663 D.L ℚ)⁻¹ * αᵀ * w825663 D.L ℚ) (by
        rw [mul_assoc _ αᵀ, mul_assoc, w973862 h.1, nonsing_inv_mul _ (w084195 D.mem).isUnit])]
    simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm q]
  have o : w802580 D q 1 := ⟨w597340, w377220 q0 (nsmul_mem (one_mem _) _)⟩
  generalize d * q = Q at w828684 w456038
  haveI : NeZero (3 * Q ^ 2) := ⟨by positivity⟩
  choose! B hB using fun α h => (w456038 α h).1
  choose r r1 r2 using fun t : w427199 D.n (ZMod (3 * Q ^ 2)) => show ∃ β, w802580 D q β ∧ ∀ α, w802580 D q α →
      (B α).map (Int.castRingHom _) = t → (B β).map (Int.castRingHom _) = t from
    (em (∃ α, w802580 D q α ∧ (B α).map (Int.castRingHom _) = t)).elim (fun ⟨α, a, b⟩ => ⟨α, a, fun _ _ _ => b⟩)
      fun z => ⟨1, o, fun α a b => absurd ⟨α, a, b⟩ z⟩
  obtain ⟨a, ⟨e⟩⟩ := Finite.exists_equiv_fin (w427199 D.n (ZMod (3 * Q ^ 2)))
  have w475049 : ∀ i, w802580 D q ((Fin.cons 1 (r ∘ e.symm) : Fin (a + 1) → w427199 D.n ℚ) i) := Fin.cases o fun i => r1 _
  refine ⟨a, 3 * Q ^ 2, Fin.cons 1 (r ∘ e.symm), by positivity, rfl, fun M M0 m => ⟨M0, ⟨Q, m, fun i =>
    ⟨⟨(w475049 i).1, w377220 w828684 (w456038 _ (w475049 i)).1⟩, w886663 (w475049 i).1, w377220 w828684 (w456038 _ (w475049 i)).2⟩⟩, fun i γ g => ?_⟩, fun α h => ?_⟩
  · obtain ⟨S, s, c⟩ := w358394 (w475049 i).1 (w456038 _ (w475049 i)).1 (w456038 _ (w475049 i)).2 m (w751940 g)
    obtain ⟨δ, w747348, w583709⟩ := w728312 (w846888 (w846888 (w475049 i).1 (w287438 g)) (w886663 (w475049 i).1)) s c
    exact ⟨δ, w747348, by rw [w583709, nonsing_inv_mul_cancel_right _ _ (w823828 (w475049 i).1)]⟩
  · obtain ⟨S, s, c⟩ := w670186.1 (w014140.2 (r2 _ α h rfl).symm)
    refine ⟨(e ((B α).map (Int.castRingHom _))).succ, ?_⟩
    rw [Fin.cons_succ, Function.comp_apply, e.symm_apply_apply]
    have b := r1 ((B α).map (Int.castRingHom _))
    generalize r _ = β at b c
    rw [hB α h, hB β b] at c
    have c' : α = β + (3 * Q) • S := w772506 w828684 (by rw [c, smul_add, smul_smul]; congr 2; ring)
    obtain ⟨δ, w747348, w583709⟩ := w728312 (M := 3) (w846888 h.1 (w886663 b.1)) (mul_mem s (w456038 β b).2) (by
      rw [c', add_mul, mul_nonsing_inv _ (w823828 b.1), smul_mul_assoc, mul_smul_comm, smul_smul])
    exact ⟨δ, w747348, by rw [w583709, nonsing_inv_mul_cancel_right _ _ (w823828 b.1)]⟩

theorem w772619 {κ : Type} {u v : κ → ℂ} (h : w478944 u v) (a b : κ) : v b / v a = u b / u a := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0
theorem w854379 {κ : Type} {u v : κ → ℂ} (h : w478944 u v) (a : κ) : v a ≠ 0 ↔ u a ≠ 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_ne_zero_iff_left s0
theorem w416847 {κ : Type} {u v : κ → ℂ} {a : κ} (u0 : u a ≠ 0) (v0 : v a ≠ 0) (h : ∀ b, v b / v a = u b / u a) : w478944 u v :=
  ⟨v a / u a, div_ne_zero v0 u0, funext fun b => ((div_eq_iff v0).1 (h b)).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)⟩
theorem w031811 {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯} (h : D.Base M θ 𝒯) (g : γ ∈ D.w499190 M) (m : y ∈ D.X) :
    w478944 (θ y) (θ (v089970 γ y)) := (h.sep _ m _ (w308752 g m)).2 ⟨γ, g, rfl⟩
theorem v395425 {a : ℕ} {𝒜 : Fin a → w427199 D.n ℚ} (h : w816164 M 𝒜) : 3 ∣ M := h.2.1.elim fun _ k => (dvd_mul_right _ _).trans k.1
theorem w462446 (C : D.v410370) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1

theorem w670872 (hk : w678707) (pc : w516496) : w994896 := by
  rintro D C M a 𝒜 σ x x' u L w209388 w966821 m c c₀ (j | ⟨i, s, t⟩)
  · exact (map_div₀ σ _ _).trans (w772619 ((C.ex M σ L.1 (v395425 L) w966821).2 _ _ _ m c).2.2 c₀ j).symm
  obtain ⟨M0, ⟨q, ⟨k, hM⟩, hq⟩, -⟩ := L
  obtain ⟨⟨I, a1⟩, I', a2⟩ := hq i
  change σ (C.θ 3 (v481252 D (𝒜 i) x) t / C.θ 3 (v481252 D (𝒜 i) x) s) = C.θ 3 (v481252 D (𝒜 i) x') t / C.θ 3 (v481252 D (𝒜 i) x') s
  generalize 𝒜 i = α at I I' a1 a2
  have w := C.wf _ _ _ _ m
  obtain ⟨z, v, m', c'⟩ := (C.ex 3 σ three_pos dvd_rfl w209388).1 _ (w430380 I w.1)
  obtain ⟨β, J, ⟨d, A, B, d0, hA, hB, l⟩, rfl, -⟩ := hk D D (w964141 C) (w964141 C) σ α x x' z u v (pc D D C C) I m m'
  obtain ⟨u', -, e⟩ := C.inv _ _ _ _ m
  have w314287 := Nat.mul_pos d0 M0
  have c1 : w217210 M (u' (d * M)) 1 := by
    have := w587449 (w608540 (A := u' (d * M))) (w917721 (w125699 (w.2.2.2.1 _ _ w314287 (dvd_mul_left M d))) c)
    rw [mul_one] at this
    exact w917721 (w125699 this) (w825642 (dvd_mul_left _ _) (e _ w314287))
  obtain ⟨S, s1, e1⟩ := w358394 I (w863114 a1) (w863114 a2) ⟨k, hM⟩ c1
  obtain ⟨V, s2, e2⟩ := w894007 (w917721 (w125699 ((C.wf _ _ _ _ m').2.2.2.1 3 _ w314287
    (((dvd_mul_right _ _).trans ⟨k, hM⟩).mul_left d))) c')
  obtain ⟨R', w624511, w694113⟩ := w894007 (w641549 (e _ w314287))
  obtain ⟨R, w886459, w033666⟩ := w670186.1 (l _ w314287)
  have hB' : w622489 _ B = d • β := hB.trans (Nat.cast_smul_eq_nsmul _ _ _)
  rw [map_mul] at w694113
  rw [map_mul, map_mul, show w622489 _ A = d • α from hA.trans (Nat.cast_smul_eq_nsmul _ _ _), hB', mul_smul_comm,
    smul_mul_assoc, mul_smul, ← smul_add] at w033666
  have w574061 : β = w622489 _ (v (d * M)) * α * w622489 _ (u' (d * M)) - M • (R * w622489 _ (u' (d * M)) + w622489 _ B * R') := by
    rw [w772506 d0 w033666, add_mul, mul_assoc β, w694113, hB', mul_add, mul_one]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨δ, w747348, w583709⟩ := w728312 (M := 3) (w846888 J I') (sub_mem (add_mem s2 (mul_mem ⟨v (d * M), rfl⟩ s1)) (nsmul_mem (mul_mem
      (add_mem (mul_mem w886459 ⟨u' (d * M), rfl⟩) (mul_mem ⟨B, rfl⟩ w624511)) (w863114 a2)) (q * k))) (by
    refine (congrArg (· * α⁻¹) w574061).trans ?_
    generalize R * w622489 _ (u' (d * M)) + w622489 _ B * R' = W
    beta_reduce
    rw [sub_mul, mul_assoc _ α, mul_assoc _ (α * _), e1, mul_add, mul_one]
    simp only [smul_mul_assoc, mul_smul_comm]
    generalize w622489 _ (v (d * M)) * S = W'
    rw [e2, hM]
    module)
  have p := w031811 (w462446 C) w747348 (w430380 I w.2.1)
  rw [← w442933, w583709, ← w873907, nonsing_inv_mul_cancel_right _ _ (w823828 I)] at p
  exact (map_div₀ σ _ _).trans ((w772619 ((C.ex 3 σ three_pos dvd_rfl w209388).2 _ _ _ m' c').2.2 s t).symm.trans (w772619 p s t))

end w581521.Z.v080436

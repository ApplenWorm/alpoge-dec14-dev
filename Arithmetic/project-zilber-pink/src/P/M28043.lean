import P.M11442

set_option autoImplicit false
noncomputable section
namespace w581521.w248003.A
open Matrix Filter Topology IsUltrametricDist w581521.L w581521.E.w590302 Module
open NormedSpace (exp)
open E (v734540 w265173 w625294)
open w209888 (w579530 w361079)
open E.w541783 (v424036 w487894 w271790)
open w692049 (w277309)
variable {n l : ℕ} [Fact l.Prime] {L : w148367 n}

theorem w326945 (mk : w167885 n) {Q : w427199 n ℤ} (hQ : (v930430 ℝ Q).PosDef) {s s' : w427199 n ℚ_[l]} (i : s' * s = 1)
    (q : sᵀ * v930430 ℚ_[l] Q * s = v930430 ℚ_[l] Q) {ι : Type} [Finite ι] (F : ∀ (R : Type) [CommRing R], w427199 n R → w427199 n R → ι → R)
    (f1 : ∀ (R : Type) [CommRing R] (S : Subring R) e e', w231743 S e → w231743 S e' → ∀ p, F R e e' p ∈ S)
    (f2 : ∀ (R R' : Type) [CommRing R] [CommRing R'] (f : R →+* R') e e' p, f (F R e e' p) = F R' (f.mapMatrix e) (f.mapMatrix e') p)
    (w207706 : ∀ (k : ℕ) u u', F ℚ_[l] (s ^ k * u) (u' * s' ^ k) = F ℚ_[l] u u') {ε : ℝ} (h : 0 < ε) :
    ∃ (e e' g g' : w427199 n ℚ) (k j : ℕ), 0 < j ∧ e * e' = 1 ∧ g * g' = 1 ∧ w231743 (w447730 l) (g * e') ∧ w231743 (w447730 l) (e * g') ∧
      F ℚ e e' = F ℚ g g' ∧ ‖s' ^ (k + j) * v083616 ℚ_[l] (g * e') * s ^ k - 1‖ < ε := by
  obtain ⟨C, H⟩ := v040221 (l := l) mk hQ
  have w919495 : ∀ k : ℕ, s' ^ k * s ^ k = 1 := fun k => pow_mul_pow_eq_one k i
  choose e e' G b using fun k : ℕ => H _ _ (w919495 k) (inv_pow' q k)
  obtain ⟨X, -, φ, w097175, tt⟩ := (isCompact_closedBall (0 : w427199 n ℚ_[l]) 1).tendsto_subseq
    (x := fun k : ℕ => s' ^ k * v083616 ℚ_[l] (e k)) fun k => mem_closedBall_zero_iff.2 (G k).b
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 tt.cauchySeq ε h
  choose B hB using f1 _ w053045 (of fun i j k => e k i j) (of fun i j k => e' k i j)
    (fun i j => ⟨C, fun k => (b k i j).1⟩) fun i j => ⟨C, fun k => (b k i j).2⟩
  have mem : ∀ k p, F ℚ (e k) (e' k) p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉ := fun k p => by
    obtain ⟨z, hz⟩ := w573527 (f1 _ _ _ _ (G k).s (G k).s' p) (by
      have m := f1 _ _ _ _ (w777762.1 (G k).b) (w777762.1 (G k).b') p
      rw [← w207706 k, ← mul_assoc, mul_assoc _ (s ^ k), mul_eq_one_comm.1 (w919495 k), one_mul, mul_one, ← f2] at m
      exact m)
    have v := hB p k
    rw [show F (ℕ → ℚ) (of fun i j k => e k i j) (of fun i j k => e' k i j) p k = F ℚ (e k) (e' k) p from
      f2 _ _ (Pi.evalRingHom (fun _ : ℕ => ℚ) k) _ _ p, hz, Rat.cast_intCast] at v
    refine ⟨z, abs_le.1 ?_, hz.symm⟩
    exact_mod_cast v.trans (Int.le_ceil _)
  obtain ⟨x, y, lt, eq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => F ℚ (e (φ (N + k))) (e' (φ (N + k))))
    (t := {f | ∀ p, f p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉}) (fun k => mem _)
    (Set.Finite.pi' fun p => (Set.finite_Icc _ _).image _)
  have d := hN (N + y) le_self_add (N + x) le_self_add
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (w097175 (Nat.add_lt_add_left lt N))
  simp only [Function.comp, dist_eq_norm] at d
  generalize φ (N + x) = k at hj eq d
  generalize φ (N + y) = k' at hj eq d
  refine ⟨e k, e' k, e k', e' k', k, j + 1, j.succ_pos, (G k).inv, (G k').inv, (G k').s.mul (G k).s', (G k).s.mul (G k').s', eq,
    lt_of_eq_of_lt ?_ ((w962180 (G k).b' _).trans_lt d)⟩
  rw [sub_mul, mul_assoc (s' ^ k), ← mul_assoc (v083616 _ (e k)), ← map_mul, (G k).inv, map_one, one_mul, w919495, ← add_assoc, ← hj, map_mul]
  simp only [mul_assoc]

theorem w103359 (𝒩 : Submodule ℚ_[l] (w427199 n ℚ_[l])) {t : ℕ → ℚ_[l]} {a : ℕ → w427199 n ℚ_[l]} {X} (h : ∀ i, t i ≠ 0 ∧ 1 + t i • a i - 1 ∈ 𝒩)
    (ha : Tendsto a atTop (𝓝 X)) : X ∈ 𝒩 := 𝒩.closed_of_finiteDimensional.mem_of_tendsto ha (.of_forall fun i =>
  (𝒩.smul_mem_iff (h i).1).1 (add_sub_cancel_left 1 (t i • a i) ▸ (h i).2))

theorem w421993 {J : w295602 n ℝ} (w513829 : J ∈ w715738 L) {w : w427199 n ℚ_[l]} (a : w954675 L w) (d : ‖w - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) :
    ∃ y, (∀ 𝒩 : Submodule ℚ_[l] (w427199 n ℚ_[l]), (∀ m : ℕ, w ^ m - 1 ∈ 𝒩) → ad L ℚ_[l] y ∈ 𝒩) ∧
      (∀ G : Submonoid (w427199 n ℚ_[l]), w ∈ G → w599387 l G (ad L ℚ_[l] y)) ∧ (∀ z, ad L ℚ_[l] y *ᵥ z = 0 → w *ᵥ z = z) ∧
      ∀ s, w954675 L s → s *ᵥ y = y → w * s = s * w := by
  obtain ⟨b, X, a1, a2, a3⟩ := w553964 (l := l) d
  obtain ⟨y, rfl⟩ := E.w541783.w107538 w513829 X _ b (fun k => ⟨pow_ne_zero k w702372, by rw [a1]; exact w011938 a _⟩) w978236 a2
  refine ⟨y, fun 𝒩 h => w103359 𝒩 (fun k => ⟨pow_ne_zero k w702372, by rw [a1]; exact h _⟩) a2,
    fun G m => w599387.w716053 (fun k => by rw [a1]; exact pow_mem m _) a2, fun z hz => ?_, fun s hs e => w070838 d a1 a2 (by rw [hs y, e])⟩
  have e1 := a3 (of fun i _ => z i) (Matrix.ext fun i _ => congrFun hz i)
  have e2 : (w - 1) *ᵥ z = 0 := funext fun i => congrFun (congrFun e1 i) i
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at e2

theorem w248529 {V : w579530 n ℚ_[l]} {A : w427199 n ℚ_[l]} (s : ∀ x ∈ V, A *ᵥ x ∈ V) (h : ∀ x ∈ V, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ A *ᵥ (x - A *ᵥ z) = 0 := by
  have le : V.map A.mulVecLin ≤ V := by rintro _ ⟨x, m, rfl⟩; exact s x m
  have inj : ∀ x ∈ V.map A.mulVecLin, A *ᵥ x = 0 → x = 0 := by rintro _ ⟨x, m, rfl⟩; exact h x m
  have e := Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono (f := A.mulVecLin) le) (w562438 inj)
  obtain ⟨C, -, hC⟩ := ((A * A).mulVecLin.domRestrict (V.map A.mulVecLin)).exists_antilipschitzWith
    (eq_bot_iff.2 fun x m => Subtype.ext (inj _ x.2 (h _ (le x.2) ((mulVec_mulVec _ _ _).trans m))))
  refine ⟨max 1 (C * ‖A‖), le_max_left _ _, fun x m => ?_⟩
  obtain ⟨y, my, w445233⟩ := e.ge ⟨x, m, rfl⟩
  obtain ⟨z, w646542, rfl⟩ := e.ge my
  replace w445233 : A *ᵥ A *ᵥ z = A *ᵥ x := w445233
  have d : dist z 0 ≤ C * dist ((A * A) *ᵥ z) ((A * A) *ᵥ 0) := hC.le_mul_dist ⟨z, w646542⟩ 0
  rw [mulVec_zero, dist_zero_right, dist_zero_right, ← mulVec_mulVec, w445233] at d
  exact ⟨z, le w646542, d.trans ((mul_le_mul_of_nonneg_left (w645121 A x) C.2).trans ((mul_assoc _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))), by rw [mulVec_sub, w445233, sub_self]⟩

section
variable {π π' : w427199 n ℚ_[l]}
theorem w544353 {W : w579530 n ℚ_[l]} {v : w427199 n ℚ_[l]} (h : w403459 L W v) (k : ∀ x ∈ W, ad L ℚ_[l] x ∈ w768082 π π') : w228282 L π π' v :=
  w793695.2 ⟨h.1, NonUnitalAlgebra.adjoin_le (S := w768082 π π') (by rintro _ ⟨x, m, rfl⟩; exact k x m) h.2.2⟩
variable (L π π') in
def w065886 (ζ : w427199 n ℚ_[l]) : Prop := w228282 L π π' ζ ∧ ‖ζ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 ∧ ∀ g, w228282 L π π' g → g * ζ = ζ * g
theorem w065886.v308409 {ζ : w427199 n ℚ_[l]} (h : w065886 L π π' ζ) : ‖ζ‖ ≤ 1 ∧ ∃ ζ', w065886 L π π' ζ' ∧ ζ * ζ' = 1 := by
  obtain ⟨ζ', i, b, b'⟩ := w244725 (h.2.1.trans_lt (pow_lt_one₀ w575353.le v385814 two_ne_zero))
  refine ⟨b, ζ', ⟨h.1.v308409 i, ?_, fun g a => ?_⟩, i⟩
  · rw [norm_sub_rev, show 1 - ζ' = (ζ - 1) * ζ' by rw [sub_mul, i, one_mul]]
    exact (w962180 b' _).trans h.2.1
  · rw [← mul_one (ζ' * g), ← i, ← mul_assoc, mul_assoc ζ', h.2.2 g a, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
theorem w065886.v122109 : w065886 L π π' 1 := ⟨w228282.v122109, by simp, by simp⟩
variable (L π π') in
def w646542 (H : Submonoid (w427199 n ℚ_[l])) : Submonoid (w427199 n ℚ_[l]) where
  carrier := {g | ∃ α ∈ H, w228282 L π π' α ∧ ∃ ζ, w065886 L π π' ζ ∧ g = α * ζ}
  one_mem' := ⟨1, one_mem _, w228282.v122109, 1, w065886.v122109, (one_mul 1).symm⟩
  mul_mem' := by
    rintro _ _ ⟨α, m, a, ζ, z, rfl⟩ ⟨β, m', a', ξ, z', rfl⟩
    refine ⟨_, mul_mem m m', a.mul a', ζ * ξ, ⟨z.1.mul z'.1, ?_, fun g b => by
      rw [← mul_assoc, z.2.2 g b, mul_assoc, z'.2.2 g b, mul_assoc]⟩, by
      rw [mul_assoc, ← mul_assoc ζ, ← z.2.2 β a', mul_assoc, mul_assoc]⟩
    rw [show ζ * ξ - 1 = ζ * (ξ - 1) + (ζ - 1) by noncomm_ring]
    exact w550453 ((w110838 z.v308409.1 _).trans z'.2.1) z.2.1
theorem w105641 (H : Submonoid (w427199 n ℚ_[l])) {c : w295602 n ℚ_[l]} (li : ad L ℚ_[l] c ∈ w768082 π π') (f : π' *ᵥ c = c) :
    w599387 l (w646542 L π π' H) (ad L ℚ_[l] c) := fun ε e => by
  have p2 := pow_pos (w575353 (l := l)) 2
  filter_upwards [v952861 (l := l) ‖c‖ p2, v952861 (l := l) (‖c‖ ^ 2) (mul_pos e p2)] with k w456038 w475049
  have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k w702372
  obtain ⟨h, -, r, w485201, b⟩ := w777300 (L := L) (Submodule.smul_mem _ ((l : ℚ_[l]) ^ k) (Submodule.mem_span_singleton_self c))
    (by rw [norm_smul, norm_pow]; exact w456038.le)
  have w219224 : ∀ {p p' : w427199 n ℚ_[l]}, ad L ℚ_[l] c ∈ w768082 p p' → w228282 L p p' _ := fun m => w544353 h fun x a => by
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 a
    rw [w758509]; exact SMulMemClass.smul_mem d m
  refine ⟨ad L ℚ_[l] c + ((l : ℚ_[l]) ^ k)⁻¹ • r, ⟨1, one_mem _, w228282.v122109, _, ⟨w219224 li, w993821 h, fun g a =>
    (w219224 (p := g) (p' := 0) ⟨by rw [a.1 c, a.v062926 f], mul_zero _⟩).2.1.symm⟩, ?_⟩, ?_⟩
  · rw [one_mul, w485201, smul_add, smul_inv_smul₀ t0, w758509, add_assoc]
  · rw [add_sub_cancel_left, norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.2 t0)]
    rw [norm_smul, mul_pow, pow_two ‖(l : ℚ_[l]) ^ k‖, mul_assoc] at b
    rw [← norm_pow] at w475049
    exact lt_of_mul_lt_mul_right (b.trans_lt ((mul_lt_mul_of_pos_left w475049 (norm_pos_iff.2 t0)).trans_eq (mul_assoc _ _ _).symm)) p2.le
end

theorem w499629 {ζ : w427199 n ℚ_[l]} (h : ‖ζ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) (N : ℕ) : ‖ζ ^ l ^ N - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (N + 1) := by
  have p0 := w575353 (l := l)
  induction N with
  | zero => simpa using h.trans (pow_le_of_le_one p0.le v385814.le two_ne_zero)
  | succ N ih =>
    obtain ⟨c, d, e⟩ := w919658 (ih.trans (pow_le_one₀ p0.le v385814.le)) l
    rw [add_sub_cancel, ← pow_mul, ← pow_succ] at e
    rw [e, add_assoc, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℚ_[l], pow_succ' _ (N + 1)]
    exact w550453 ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ih p0.le)) ((norm_mul_le _ _).trans (mul_le_mul
      (d.trans (ih.trans (pow_le_of_le_one p0.le v385814.le N.succ_ne_zero))) ih (norm_nonneg _) p0.le))

omit [Fact l.Prime] in
theorem w257436 {D : w063846} {M : ℕ} {γ : w473129 D.n} : γ ∈ D.w499190 M ↔ γ ∈ D.w499190 1 ∧ v930430 (ZMod M) γ.1 = 1 := by
  rw [(w229411 D M).1, (w229411 D 1).1, ← sub_eq_zero, ← map_one (v930430 (ZMod M)), ← map_sub, ← Matrix.ext_iff]
  exact ⟨fun h => ⟨⟨h.1, fun _ _ => one_dvd _⟩, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 (h.2 i j)⟩,
    fun h => ⟨h.1.1, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 (h.2 i j)⟩⟩

variable {D : w063846} {π π' : w427199 D.n ℚ} (r : v667774 D.L π π')
include r
theorem w694385 {M : ℕ} (M0 : 0 < M) (sp : ∀ x, π *ᵥ x = x → ad D.L ℚ x ∈
      Submodule.span ℚ {A | ∃ γ ∈ D.w499190 3, w228282 D.L π π' (w656176 ℚ γ) ∧ A = w656176 ℚ γ - 1}) :
    ∃ ε > 0, ∀ g, w228282 D.L (v083616 ℚ_[l] π) (v083616 ℚ_[l] π') g → ‖g - 1‖ ≤ ε → ∀ ε' > 0,
      ∃ g' ∈ w646542 D.L (v083616 ℚ_[l] π) (v083616 ℚ_[l] π') (v424036 l (D.w499190 M)), ‖g' - g‖ < ε' := by
  have w609610 : ∀ S : Submodule ℚ_[l] (w427199 D.n ℚ_[l]), (∀ γ ∈ D.w499190 3, w228282 D.L (v083616 ℚ_[l] π) (v083616 ℚ_[l] π') (w656176 ℚ_[l] γ) → w656176 ℚ_[l] γ - 1 ∈ S) →
      ∀ x, ad D.L ℚ_[l] (v083616 ℚ_[l] π *ᵥ x) ∈ S := fun S hS x =>
    (Submodule.span_le (p := S.comap (w447472 D.L ℚ_[l] ∘ₗ (v083616 ℚ_[l] π).mulVecLin))).2 (by
      rintro _ ⟨x, -, rfl⟩
      show ad D.L ℚ_[l] (v083616 ℚ_[l] π *ᵥ _) ∈ S
      rw [w242750, ← w022520]
      have m := sp _ (r.pp x)
      generalize ad D.L ℚ (π *ᵥ x) = A at m
      induction m using Submodule.span_induction with
      | mem A m =>
        obtain ⟨γ, m, a, rfl⟩ := m
        have e : v083616 ℚ_[l] (w656176 ℚ γ) = w656176 ℚ_[l] γ := w743660 γ.1
        rw [map_sub, map_one, e]
        exact hS γ m (e ▸ a.map ℚ_[l])
      | zero => rw [map_zero]; exact S.zero_mem
      | add A B _ _ a b => rw [map_add]; exact S.add_mem a b
      | smul c A _ a => rw [w315169]; exact S.smul_mem _ a) ((w395428 (U := ⊤)).2 fun _ => trivial)
  replace r := r.map ℚ_[l]
  generalize v083616 ℚ_[l] π = P at r w609610 ⊢
  generalize v083616 ℚ_[l] π' = P' at r w609610 ⊢
  have u := w084195 (R := ℚ_[l]) D.mem
  have w462446 := w487894 (l := l) (D.w499190 3)
  have w109143 : ∀ g ∈ w646542 D.L P P' (v424036 l (D.w499190 M)), w228282 D.L P P' g := by rintro _ ⟨α, -, a, ζ, z, rfl⟩; exact a.mul z.1
  have w236842 : w488775 (w646542 D.L P P' (v424036 l (D.w499190 M))) := by
    rintro _ ⟨α, m, a, ζ, z, rfl⟩
    obtain ⟨b, α', m', i, -⟩ := w487894 _ α m
    obtain ⟨b', ζ', z', i'⟩ := z.v308409
    have e : α * ζ * (α' * ζ') = 1 := by rw [mul_assoc, z'.2.2 α' (a.v308409 i), ← mul_assoc ζ, i', one_mul, i]
    exact ⟨(w110838 b _).trans b', _, ⟨α', m', a.v308409 i, ζ', z', rfl⟩, e, mul_eq_one_comm.1 e⟩
  obtain ⟨W, hW⟩ : ∃ W : w579530 D.n ℚ_[l], ∀ x, x ∈ W ↔ w599387 l (w646542 D.L P P' (v424036 l (D.w499190 M))) (ad D.L ℚ_[l] x) :=
    ⟨(v833398 l _).comap (w447472 D.L ℚ_[l]), fun _ => Iff.rfl⟩
  have id : ∀ y, ad D.L ℚ_[l] (P *ᵥ y) ∈ w271790 (W : Set (w295602 D.n ℚ_[l])) W := w609610 _ fun γ m a x w382937 => by
    rw [sub_mulVec, one_mulVec]
    refine W.sub_mem ((hW _).2 fun ε he => ?_) w382937
    rw [a.1.w819044 (w619373 γ).1]
    filter_upwards [(hW x).1 w382937 ε he] with k ⟨b, ⟨_, ⟨δ, m', rfl⟩, a', ζ, z, e⟩, d⟩
    have w465623 := a.v308409 (w619373 γ).1
    have m1 := w912113 (one_dvd 3) m
    refine ⟨w656176 ℚ_[l] γ * b * w656176 ℚ_[l] γ⁻¹, ⟨_, ⟨γ * δ * γ⁻¹, w257436.2 ⟨mul_mem (mul_mem m1 (w257436.1 m').1) (inv_mem m1), by
      rw [Units.val_mul, Units.val_mul, map_mul, map_mul, (w257436.1 m').2, mul_one, ← map_mul, γ.mul_inv, map_one]⟩, by
      rw [w283727, w283727]⟩, (a.mul a').mul w465623, ζ, z, ?_⟩, ?_⟩
    · rw [mul_assoc _ _ ζ, z.2.2 _ w465623, ← mul_assoc, mul_assoc _ _ ζ, ← e, mul_add, add_mul, mul_one, (w619373 γ).1, mul_smul_comm,
        smul_mul_assoc]
    · rw [← sub_mul, ← mul_sub]
      exact ((w962180 (w462446 _ ⟨_, inv_mem m, rfl⟩).1 _).trans (w110838 (w462446 _ ⟨_, m, rfl⟩).1 _)).trans_lt d
  have w364621 : ∀ y, ad D.L ℚ_[l] y ∈ w768082 P P' → y - P *ᵥ y ∈ W := fun y li => (hW _).2 (w105641 _ (by
    rw [w550753]; exact sub_mem li (r.v430934 (r.pp y))) (r.w433060 _ (r.v089970 li.1)))
  obtain ⟨o, w802905, w538570⟩ := w373250 (K := ℚ_[l]) D.mem
  have z : ∀ b ∈ o (W ⊓ LinearMap.range P.mulVecLin), P *ᵥ b = 0 := fun b w841755 => by
    have w475049 : ∀ y, ad D.L ℚ_[l] (P *ᵥ y) ∈ w271790 {P *ᵥ b} ⊥ := w609610 _ fun γ m a x w382937 => by
      obtain rfl : x = P *ᵥ b := w382937
      haveI : NeZero M := ⟨M0.ne'⟩
      obtain ⟨i, i0, m768693⟩ : ∃ i, 0 < i ∧ w656176 ℚ_[l] γ ^ i ∈ v424036 l (D.w499190 M) := ⟨Nat.card (w427199 D.n (ZMod M))ˣ, Nat.card_pos, γ ^ _,
        w257436.2 ⟨pow_mem (w912113 (one_dvd 3) m) _, congrArg Units.val ((map_pow (Units.map (v930430 (ZMod M)).toMonoidHom) γ _).trans
          pow_card_eq_one')⟩, (map_pow (v930430 ℚ_[l]) γ.1 _).symm⟩
      obtain ⟨j, w271445, w732350⟩ := w857491 (w487894 _) m768693 (pow_pos (w575353 (l := l)) 2)
      have w934057 := (a.pow i).pow j
      obtain ⟨w, w247127, w187560, w850106, -⟩ := w421993 D.mem w934057.1 w732350.le
      have li := w247127 (w768082 P P').toSubmodule fun m => (w793695.1 (w934057.pow m)).2
      have w383109 : P *ᵥ w ∈ W := by
        simpa using sub_mem ((hW w).2 (w187560 _ ⟨_, pow_mem m768693 j, w934057, 1, w065886.v122109, (mul_one _).symm⟩)) (w364621 w li)
      have e2 := w850106 (P *ᵥ b) (by
        rw [← r.act' li.1 (r.pp b), mulVec_mulVec b, r.sub, ← mulVec_mulVec]
        exact w145796 u fun x => by
          rw [← r.v027078, ← neg_eq_zero, ← w519622, w605519, neg_dotProduct, (w802905 _ b).1 w841755 _ ⟨id x _ w383109, r.v056009 _ ⟨_, rfl⟩ _ ⟨_, rfl⟩⟩,
            neg_zero])
      choose A hA using (((w229411 D 3).1 γ).1 m).2
      have w694113 : γ.1 - 1 = (3 : ℤ) • (of A : w427199 D.n ℤ) := Matrix.ext fun p q => hA p q
      have w033666 := E.w541783.w410811 (P *ᵥ b) (i * j) (mul_pos i0 w271445).ne' (of A) (by
        rw [← w694113, add_sub_cancel, map_sub, map_pow, map_one, sub_mulVec, one_mulVec, pow_mul]; exact sub_eq_zero.2 e2)
      rw [← w694113, map_sub, map_one] at w033666
      exact w033666
    rw [← r.pp, ← r.w433060 (P *ᵥ b) (ext_iff_mulVec.2 fun y => by
      rw [← mulVec_mulVec, w605519, show _ *ᵥ P *ᵥ b = 0 from w475049 y _ rfl, neg_zero, zero_mulVec]), mulVec_mulVec, r.o, zero_mulVec]
  refine E.w590302.w955998 (l := l) w236842 {g | w228282 D.L P P' g} (fun g m x w382937 => (w109143 g m).mul w382937) fun X t a h1 h2 h3 => ?_
  obtain ⟨y, rfl⟩ := E.w541783.w107538 D.mem X t a (fun i => ⟨(h1 i).1, (h1 i).2.1⟩) h2 h3
  have li := w103359 (w768082 P P').toSubmodule (fun i => ⟨(h1 i).1, (w793695.1 (h1 i).2).2⟩) h3
  rw [← hW, ← sub_add_cancel y (P *ᵥ y)]
  refine add_mem (w364621 y li) ((w538570 (W ⊓ LinearMap.range P.mulVecLin)).le ((w802905 _ _).2 fun x w382937 => ?_)).1
  rw [← r.v027078, z x w382937, zero_dotProduct]

theorem w841319 (mk : w167885 D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {t : w295602 D.n ℚ} {x : w295602 D.n ℝ} (hx : x ∈ D.X)
    (w408590 : ad D.L ℚ t * π = π * ad D.L ℚ t) (w733626 : ad D.L ℝ x * v083616 ℝ π = v083616 ℝ π * ad D.L ℝ x)
    (w370229 : (ad D.L ℝ fun i => (t i : ℝ)) *ᵥ x = 0) (pd : (-(w825663 D.L ℝ * w178655 D.L fun i => (t i : ℝ))).PosDef)
    {s s' : w427199 D.n ℚ_[l]} (i : s * s' = 1) (a : w228282 D.L (v083616 ℚ_[l] π) (v083616 ℚ_[l] π') s)
    (h : ∀ z, v083616 ℚ_[l] π *ᵥ z = z → (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → s *ᵥ z = z ∧
      ∀ z', v083616 ℚ_[l] π *ᵥ z' = z' → (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z' = 0 → ad D.L ℚ_[l] z *ᵥ z' = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ w265173 D l M, ∃ (j : ℕ) (w : w427199 D.n ℚ_[l]), 0 < j ∧ w228282 D.L (v083616 ℚ_[l] π) (v083616 ℚ_[l] π') w ∧ ‖w - 1‖ < ε ∧
      v083616 ℚ_[l] τ = s ^ j * w := by
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose T hT using hd
  replace d0 := nonZeroDivisors.ne_zero d0
  obtain ⟨c₁, P, c1, w188036⟩ := w047945 π
  obtain ⟨c₂, P', c2, w482264⟩ := w047945 π'
  have w568198 : ∀ (K : Type) [Field K] [CharZero K], (fun i => (T i : K)) = (d : K) • fun i => (t i : K) := fun K _ _ =>
    funext fun i => by simpa using congrArg (Rat.cast : ℚ → K) (hT i)
  have w876792 : ∀ (K : Type) [Field K] [CharZero K], v930430 K (-(w825663 D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2))) =
      ((d : K) * d) • -(w825663 D.L K * w178655 D.L fun i => (t i : K)) := fun K _ _ => by
    have := w600122 (L := D.L) (Int.castRingHom K) T
    simp only [eq_intCast] at this
    rw [map_neg, map_mul, map_add, w669053, w669053, map_one, map_pow, w367697, this, w568198, w758509, w178655, smul_pow]
    simp only [mul_add, mul_smul_comm]
    push_cast
    module
  have w374330 : ∀ (K : Type) [Field K] [CharZero K] z, (ad D.L K fun i => (t i : K)) *ᵥ z = 0 →
      (ad D.L K fun i => (t i : K)) *ᵥ v083616 K π *ᵥ z = 0 := fun K _ _ z hz => by
    rw [mulVec_mulVec, ← w022520, ← map_mul, w408590, map_mul, w022520, ← mulVec_mulVec, hz, mulVec_zero]
  have fx : ∀ (K : Type) [Field K] [CharZero K] g z, w228282 D.L (v083616 K π) (v083616 K π') g → ad D.L K z * v083616 K π = v083616 K π * ad D.L K z →
      g *ᵥ v083616 K π *ᵥ z = v083616 K π *ᵥ z → g *ᵥ z = z := fun K _ _ g z a c f => by
    have := a.v062926 ((r.map K).w433060 _ ((r.map K).v089970 c))
    rwa [mulVec_sub, f, sub_left_inj] at this
  have w072722 := r.map ℚ_[l]
  have st := fx _ s (fun i => (t i : ℚ_[l])) a (by rw [← w022520, ← map_mul, w408590, map_mul]) (h _ (w072722.pp _) (w374330 _ _ (w567354 _))).1
  have i' := mul_eq_one_comm.1 i
  have p2 : 0 < ‖(l : ℚ_[l])‖ ^ 2 := pow_pos w575353 2
  obtain ⟨E, E', G, G', k, j, w271445, w680519, w882648, w617143, w020316, w772004, w080424⟩ := w326945 (l := l) mk
    (Q := -(w825663 D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2)))
    (by rw [w876792]; exact pd.smul (mul_self_pos.2 (Int.cast_ne_zero.2 d0))) i' (by
      have e1 := w954675.w178655 (y := fun i => (t i : ℚ_[l])) a.1 i
      rw [st] at e1
      rw [w876792, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul]
      conv_lhs => rw [e1]
      rw [mul_assoc, mul_assoc, mul_assoc, i', mul_one, ← mul_assoc, ← mul_assoc, a.1.w825663 i])
    (fun R _ e e' => Sum.elim (w996675 D.L T e e') (Sum.elim (fun p : _ × _ => (e' * v930430 R P * e) p.1 p.2)
      fun p : _ × _ => (e' * v930430 R P') p.1 p.2))
    (by
      rintro R _ S e e' m m' (p | p | p)
      exacts [w808579 m m' p, ((m'.mul (w231743.int P)).mul m) _ _, (m'.mul (w231743.int P')) _ _])
    (by
      rintro R R' _ _ f e e' (p | p | p)
      exacts [w182145 f p, by simp [mul_apply], by simp [mul_apply]])
    (fun k u u' => by
      have w919495 := pow_mul_pow_eq_one k i'
      have b := (a.v308409 i).pow k
      have e1 : u' * s' ^ k * v930430 ℚ_[l] P * (s ^ k * u) = u' * v930430 ℚ_[l] P * u := by
        rw [← w743660, w188036, w315169, mul_assoc u' (s' ^ k), mul_smul_comm, b.2.1, ← smul_mul_assoc, ← mul_assoc u', mul_assoc _ (s' ^ k),
          ← mul_assoc (s' ^ k), w919495, one_mul]
      have e2 : u' * s' ^ k * v930430 ℚ_[l] P' = u' * v930430 ℚ_[l] P' := by
        rw [← w743660, w482264, w315169, mul_assoc u', mul_smul_comm, b.2.2]
      funext p
      rcases p with p | p | p
      exacts [congrFun (w498550 (w011938 a.1 k) w919495 (w786718 (by rw [w568198, mulVec_smul, st]) k)) p, congrFun (congrFun e1 p.1) p.2,
        congrFun (congrFun e2 p.1) p.2]) (lt_min e p2)
  obtain ⟨w698502, w523274⟩ := w603211 (L := D.L) (T := T) w680519 w882648 (funext fun p => congrFun w772004 (.inl p))
  have e1 : E' * v930430 ℚ P * E = G' * v930430 ℚ P * G := Matrix.ext fun p q => congrFun w772004 (.inr (.inl (p, q)))
  have e2 : E' * v930430 ℚ P' = G' * v930430 ℚ P' := Matrix.ext fun p q => congrFun w772004 (.inr (.inr (p, q)))
  have w136914 : G * E' * (E * G') = 1 := by rw [mul_assoc, ← mul_assoc E', mul_eq_one_comm.1 w680519, one_mul, w882648]
  have w664350 : w228282 D.L π π' (G * E') := by
    refine ⟨w698502, smul_right_injective _ (Int.cast_ne_zero.2 c1 : (c₁ : ℚ) ≠ 0) ?_, smul_right_injective _ (Int.cast_ne_zero.2 c2 : (c₂ : ℚ) ≠ 0) ?_⟩
    · have := congrArg (fun X => G * (X * E')) e1
      simp only [mul_assoc, w680519, mul_one] at this
      simp only [← mul_smul_comm _ (G * E'), ← smul_mul_assoc _ π, ← w188036]
      rw [mul_assoc, this, ← mul_assoc, w882648, one_mul]
    · simp only [← mul_smul_comm, ← w482264]
      rw [mul_assoc, e2, ← mul_assoc, w882648, one_mul]
  generalize G * E' = τ at *
  generalize E * G' = τ' at *
  obtain ⟨w, w784294⟩ : ∃ w, w = s' ^ (k + j) * v083616 ℚ_[l] τ * s ^ k := ⟨_, rfl⟩
  rw [← w784294] at w080424
  have w496643 : (s' *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    conv_lhs => rw [← st, mulVec_mulVec, i', one_mulVec]
  have w829318 : τ *ᵥ t = t := by
    rw [w568198, mulVec_smul] at w523274
    exact smul_right_injective _ (Int.cast_ne_zero.2 d0) w523274
  have w661122 : w228282 D.L (v083616 ℚ_[l] π) (v083616 ℚ_[l] π') w := w784294 ▸ (((a.v308409 i).pow _).mul (w664350.map _)).mul (a.pow _)
  have wt : (w *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    rw [w784294, ← mulVec_mulVec, ← mulVec_mulVec, w786718 st, w242750, w829318, w786718 w496643]
  obtain ⟨y, w253539, -, y2, w501625⟩ := w421993 D.mem w661122.1 (w080424.trans_le (min_le_right _ _)).le
  have li := w253539 (w768082 _ _).toSubmodule fun m => (w793695.1 (w661122.pow m)).2
  have w223984 := h _ (w072722.pp y) (w374330 _ _ ((w605519 _ y).trans (neg_eq_zero.2 (w253539 (w271790 {fun i => (t i : ℚ_[l])} ⊥) (fun m z w646542 => by
    rw [Set.mem_singleton_iff.1 w646542, sub_mulVec, w786718 wt, one_mulVec, sub_self]; rfl) _ rfl))))
  have cm : Commute s w := (w501625 s a.1 (fx _ s y a li.1 w223984.1)).symm
  have w353366 : v083616 ℚ_[l] τ = s ^ j * w := by
    have e1 : s ^ (k + j) * w * s' ^ k = v083616 ℚ_[l] τ := by
      rw [w784294, ← mul_assoc, ← mul_assoc, pow_mul_pow_eq_one _ i, one_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
    rw [← e1, add_comm, pow_add, mul_assoc (s ^ j), (cm.pow_left k).eq, ← mul_assoc, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
  obtain ⟨C, hC⟩ := w602997 (A := ad D.L ℚ t) (B := (τ - 1) * π) fun z hz => by
    have w456038 := w374330 ℚ_[l] (fun i => (z i : ℚ_[l])) (by rw [← w022520, w242750, hz]; exact funext fun _ => Rat.cast_zero)
    have w475049 := w242750 (K := ℚ_[l]) τ (π *ᵥ z)
    rw [← w242750, w353366, ← mulVec_mulVec, y2 _ ((w072722.act' li.1 (w072722.pp _)).symm.trans (w223984.2 _ (w072722.pp _) w456038)),
      w786718 (h _ (w072722.pp _) w456038).1, w242750] at w475049
    rw [← mulVec_mulVec, sub_mulVec, one_mulVec, sub_eq_zero]
    exact funext fun i => Rat.cast_injective (congrFun w475049 i).symm
  have w796490 : v083616 ℝ τ *ᵥ x = x := fx ℝ _ x (w664350.map ℝ) w733626 (by
    have := congrArg (fun A => v083616 ℝ A *ᵥ x) hC
    simp only [map_sub, map_mul, map_one, w022520, ← mulVec_mulVec, sub_mulVec, one_mulVec, w370229, mulVec_zero] at this
    exact sub_eq_zero.1 this)
  obtain ⟨m, m0, hm⟩ := w032868 M0 c w136914 w617143 w020316
  have im := pow_mul_pow_eq_one m w136914
  have fx' : v083616 ℝ (τ ^ m) *ᵥ x = x := by rw [map_pow]; exact w786718 w796490 m
  refine ⟨τ ^ m, ⟨⟨w011938 w698502 m, fun z hz => ?_⟩, w894199 (Fact.out : l.Prime).pos im (w494090 w617143 m) (w494090 w020316 m), hm⟩, j * m, w ^ m,
    mul_pos w271445 m0, w661122.pow m, (w953290 ((w080424.trans_le (min_le_right _ _)).le.trans (pow_le_one₀ w575353.le v385814.le)) m).trans_lt
      (w080424.trans_le (min_le_left _ _)), by rw [map_pow, w353366, (cm.pow_left j).mul_pow, ← pow_mul]⟩
  exact R.w407083 (w473014 (Rat.castHom ℝ) (w011938 w698502 m)) (g' := v083616 ℝ (τ' ^ m)) (by rw [← map_mul, im, map_one])
    (connectedComponentIn_subset _ _ hx) (fx'.symm ▸ hx) (show z ∈ connectedComponentIn _ x from connectedComponentIn_eq hx ▸ hz)

end w581521.w248003.A

import P.M86513
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : v574918 l} {A : Subring R} {Ψ w306442 S : Set (Fin l → ℤ)} {g t : w427199 n R}

variable (H R) in
structure w753623 : Prop extends w161820 H R where
  w739279 : Std H
  w255345 : ∀ {i j m ν}, w129986 H i j m ν → IsUnit (m : R)
  sep : ∃ μ, ∀ a b, H.wt a ≠ H.wt b → IsUnit ((H.wt a ⬝ᵥ μ - H.wt b ⬝ᵥ μ : ℤ) : R)
theorem gen {ι : Type} [Fintype ι] (v : ι → Fin l → ℤ) (h : ∀ i, v i ≠ 0) : ∃ μ, ∀ i, v i ⬝ᵥ μ ≠ 0 := by
  by_contra! e
  have ev : ∀ i μ, MvPolynomial.eval μ (∑ k, MvPolynomial.C (v i k) * MvPolynomial.X k) = v i ⬝ᵥ μ := by simp [dotProduct]
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 (MvPolynomial.funext
    (p := ∏ i, ∑ k, MvPolynomial.C (v i k) * MvPolynomial.X k) (q := 0) fun μ => by
      obtain ⟨i, hi⟩ := e μ
      rw [map_prod, map_zero]; exact Finset.prod_eq_zero (Finset.mem_univ i) ((ev i μ).trans hi))
  exact h i (dotProduct_self_eq_zero.1 (by rw [← ev, hi, map_zero]))
theorem w129986.w470404 (c : w129986 H i j m ν) : m = (H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i := by
  have := congrFun₂ c.w059037 i i
  simp only [Matrix.smul_apply, diagonal_apply_eq, c.two, smul_eq_mul] at this
  omega
theorem Std.w507285 (σ : Std H) : ∃ c, 0 < c ∧ (∀ {i j m ν}, w129986 H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → w753623 H R := by
  obtain ⟨μ, hμ⟩ := gen (fun p : {p : Fin n × Fin n // H.wt p.1 ≠ H.wt p.2} => H.wt p.1.1 - H.wt p.1.2) fun p => sub_ne_zero.2 p.2
  obtain ⟨c, hc⟩ := Finite.exists_le fun p : Fin n × Fin n =>
    ((H.L.c p.1 * H.L.c p.2 - H.L.c p.2 * H.L.c p.1) p.1 p.1).natAbs + (H.wt p.1 ⬝ᵥ μ - H.wt p.2 ⬝ᵥ μ).natAbs
  have h1 : ∀ {i j m ν}, w129986 H i j m ν → m.natAbs ≤ c := fun {i j _ _} d => by
    rw [d.w470404]; exact le_of_add_le_left (hc (i, j))
  exact ⟨(w581521.w825663 H.L ℤ).det.natAbs + 3 + c, by omega, fun d => (h1 d).trans le_add_self, fun c' e R _ u =>
    ⟨σ.w113447 (le_of_add_le_left e) u, σ, fun d => w841299 u d.ne ((h1 d).trans (le_of_add_le_right e)), μ, fun a b f =>
      w841299 u (by rw [← sub_dotProduct]; exact hμ ⟨(a, b), f⟩) ((le_of_add_le_right (hc (a, b))).trans (le_of_add_le_right e))⟩⟩
theorem w753623.map (γ : w753623 H R) {R' : Type} [CommRing R'] (φ : R →+* R') : w753623 H R' :=
  ⟨⟨map_ofNat φ 2 ▸ γ.two.map φ, map_ofNat φ 3 ▸ γ.three.map φ, by
    rw [w947640, ← map_intCast φ, ← w947640]; exact γ.w825663.map φ, fun i hi => by
      have := congrArg (Int.castRingHom R').mapMatrix (γ.w739279.w778835 i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from w689330 i] at this
      rw [w689330]; exact this⟩, γ.w739279, fun d => map_intCast φ _ ▸ (γ.w255345 d).map φ,
    γ.sep.imp fun _ h a b e => map_intCast φ _ ▸ (h a b e).map φ⟩
theorem Std.w672810 (σ : Std H) (hi : H.wt i ≠ 0) : ∃ j m ν, w129986 H i j m ν := ⟨_, σ.w255345 hi (σ.w224517 i).choose_spec.1⟩

theorem w676317 (hi : H.wt i ≠ 0) (h : H.wt i ∈ Ψ) {a : R} (ha : a ∈ A) : x H i a ∈ U H A Ψ :=
  Submonoid.subset_closure ⟨i, hi, h, a, ha, rfl⟩
theorem w553200 (ν) {u : Rˣ} (h : u.1 ∈ A) (h' : u⁻¹.1 ∈ A) : H.w857491 ν u ∈ T H A := Submonoid.subset_closure ⟨ν, u, h, h', rfl⟩
theorem w185369 {M : Submonoid (w427199 n R)} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, x H i a ∈ M) : U H A Ψ ≤ M :=
  Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact h i a b c d)
theorem w935568 {M : Submonoid (w427199 n R)} (h : ∀ ν (u : Rˣ), u.1 ∈ A → u⁻¹.1 ∈ A → H.w857491 ν u ∈ M) : T H A ≤ M :=
  Submonoid.closure_le.2 (by rintro _ ⟨ν, u, a, b, rfl⟩; exact h ν u a b)
theorem w341660 (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ w306442) : U H A Ψ ≤ U H A w306442 := w185369 fun i a b _ c => w676317 a (h i a b) c
theorem w202949 : T H A ≤ G H Λ A := le_sup_left
theorem w599672 : U H A Λ ≤ G H Λ A := le_sup_right
theorem w828747 : w938593 H Λ A ν ≤ G H Λ A := (w341660 fun _ _ a => a.1).trans w599672
theorem w808477 (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) {a : R} (ha : a ∈ A) : x H i a ∈ G H Λ A := w599672 (w676317 hi h ha)
theorem w359530 {Λ' : v574918 l} (h : Λ ≤ Λ') : G H Λ A ≤ G H Λ' A := sup_le_sup_left (w341660 fun _ _ a => h a) _
theorem w838960 {p : w427199 n R → Prop} (h1 : p 1) (ht : ∀ t ∈ T H A, ∀ g ∈ G H Λ A, p g → p (t * g))
    (hx : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a ∈ A, ∀ g ∈ G H Λ A, p g → p (x H i a * g)) (hg : g ∈ G H Λ A) : p g := by
  have e : G H Λ A = Submonoid.closure (_ ∪ _) := (Submonoid.closure_union _ _).symm
  rw [e] at hg
  induction hg using Submonoid.closure_induction_left with
  | one => exact h1
  | mul_left y hy g hg ih =>
    rcases hy with hy | ⟨i, a, b, c, d, rfl⟩
    exacts [ht y (Submonoid.subset_closure hy) g (e.ge hg) ih, hx i a b c d g (e.ge hg) ih]
def w813652 {X : Type} [Monoid X] (M : Submonoid X) : Submonoid X where
  carrier := {g | ∃ g' ∈ M, g * g' = 1 ∧ g' * g = 1}
  one_mem' := ⟨1, one_mem _, one_mul _, one_mul _⟩
  mul_mem' := fun {a b} ⟨a', a1, a2, a3⟩ ⟨b', w747348, w583709, w462446⟩ => ⟨b' * a', mul_mem w747348 a1,
    by rw [mul_assoc, ← mul_assoc b, w583709, one_mul, a2], by rw [mul_assoc, ← mul_assoc a', a3, one_mul, w462446]⟩
theorem w296321 : T H A ≤ w813652 (T H A) := w935568 fun ν u a b => ⟨_, w553200 ν (u := u⁻¹) b a, by simp [w019502, w880083]⟩
theorem w161820.w340419 (γ : w161820 H R) : U H A Ψ ≤ w813652 (U H A Ψ) := w185369 fun i a b c d =>
  ⟨_, w676317 a b (neg_mem d), by simp [γ.w843118 a, v757584]⟩
theorem w161820.w086024 (γ : w161820 H R) : G H Λ A ≤ w813652 (G H Λ A) :=
  sup_le (fun _ h => (w296321 h).imp fun _ a => ⟨w202949 a.1, a.2⟩) fun _ h => (γ.w340419 h).imp fun _ a => ⟨w599672 a.1, a.2⟩
theorem w310763 (h : 0 ∈ S) (d : Fin n → R) : diagonal d ∈ w681938 H R S := fun _ _ a => diagonal_apply_ne _ fun e => a (by simpa [e])
theorem w235674 (h : H.wt i ∈ S) (h' : H.wt i + H.wt i ∈ S) (a : R) : x H i a - 1 ∈ w681938 H R S := by
  rw [x, add_assoc, add_sub_cancel_left, pow_two (ad H.L R (Pi.single i 1))]
  exact add_mem (Submodule.smul_mem _ _ (w911262 h)) (Submodule.smul_mem _ _
    (w680974 (w911262 (S := {H.wt i}) rfl) (w911262 (S := {H.wt i}) rfl) (by rintro _ rfl _ rfl; exact h')))
theorem w358653 (h0 : 0 ∈ S) (h : g - 1 ∈ w681938 H R S) : g ∈ w681938 H R S := sub_add_cancel g 1 ▸ add_mem h (w310763 h0 _)
variable (H R) in
def w624951 (C : AddSubmonoid (Fin l → ℤ)) : Submonoid (w427199 n R) where
  carrier := {g | w954675 H.L g ∧ g ∈ w681938 H R C}
  one_mem' := ⟨w762015, w310763 (zero_mem C) _⟩
  mul_mem' := fun a b => ⟨a.1.mul b.1, w680974 a.2 b.2 fun _ c _ d => add_mem c d⟩
theorem w424003 (C) : T H A ≤ w624951 H R C := w935568 fun ν u _ _ => ⟨w869895 ν u, w310763 (zero_mem C) _⟩
theorem w161820.w387128 (γ : w161820 H R) {C : AddSubmonoid (Fin l → ℤ)} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ C) : U H A Ψ ≤ w624951 H R C :=
  w185369 fun i a b c _ => ⟨γ.w335191 a c, w358653 (zero_mem C) (w235674 (h i a b) (add_mem (h i a b) (h i a b)) c)⟩
theorem w161820.w484050 (γ : w161820 H R) : G H Λ A ≤ w624951 H R Λ.toAddSubmonoid := sup_le (w424003 _) (γ.w387128 fun _ _ a => a)
theorem w161820.w667625 (γ : w161820 H R) (h : g ∈ G H Λ A) : Lie.v298013 H.L g :=
  let ⟨g', _, a, b⟩ := γ.w086024 h; ⟨⟨⟨g, g', a, b⟩, rfl⟩, (γ.w484050 h).1⟩
theorem w740360 (h2 : IsUnit (2 : A)) (h : g ∈ G H Λ A) (a b) : g a b ∈ A := by
  obtain ⟨g, -, rfl⟩ := (w412881 A h2 Λ).ge h; exact (g a b).2
theorem w431618 (h : w954675 H.L g) (e : ∀ a, a ≠ j → g a i = 0) (a : R) : g * x H i a = x H j (g j i * a) * g := w287013 (by
  rw [h, ← smul_mul_assoc, ← w758509]
  congr 2
  ext b
  by_cases f : b = j <;> simp [f, e]) a
theorem w358790 (h : t ∈ T H A) : ∃ d, t = diagonal d :=
  (w935568 (M := MonoidHom.mrange (diagonalRingHom (Fin n) R)) (fun _ _ _ _ => ⟨_, rfl⟩) h).imp fun _ a => a.symm
theorem w056392 (h : t ∈ T H A) (i) (a : R) : t * x H i a = x H i (t i i * a) * t :=
  w431618 (w424003 ⊤ h).1 (fun b e => by obtain ⟨d, rfl⟩ := w358790 h; exact diagonal_apply_ne _ e) a
theorem w161820.w171840 (γ : w161820 H R) : g ∈ w938593 H Λ ⊤ ν ↔ w954675 H.L g ∧ g - 1 ∈ w681938 H R (v836415 Λ ν 0) :=
  have := γ.w546453 (S := Λ) (ν := ν) fun _ a _ b => add_mem a b
  ⟨fun h => this.ge h, fun h => this.le h⟩

theorem w753623.v473848 (γ : w753623 H R) (hi : H.wt i ≠ 0) (hj : H.wt j ≠ 0) (e : H.wt i + H.wt j ≠ 0) (a b : R) :
    ∃ y ∈ U H ⊤ {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j}, x H i a * x H j b = x H j b * x H i a * y := by
  obtain ⟨ν, h1, h2⟩ := γ.w739279.w755921 hi hj e
  let S : ℕ → ℕ → Set (Fin l → ℤ) := fun s t => {v | ∃ p q : ℕ, v = (p + s) • H.wt i + (q + t) • H.wt j}
  have k : ∀ s t s' t', ∀ v ∈ S s t, ∀ w ∈ S s' t', v + w ∈ S (s + s') (t + t') := by
    rintro s t s' t' _ ⟨p, q, rfl⟩ _ ⟨p', q', rfl⟩; exact ⟨p + p', q + q', by module⟩
  have z : ∀ s t, ∀ v ∈ S s t, v ∈ S 0 0 := by rintro s t _ ⟨p, q, rfl⟩; exact ⟨p + s, q + t, rfl⟩
  have P : ∀ a : R, x H i a - 1 ∈ w681938 H R (S 1 0) := w235674 ⟨0, 0, by module⟩ ⟨1, 0, by module⟩
  have Q : ∀ a : R, x H j a - 1 ∈ w681938 H R (S 0 1) := w235674 ⟨0, 0, by module⟩ ⟨0, 1, by module⟩
  have o : (0 : Fin l → ℤ) ∈ S 0 0 := ⟨0, 0, by module⟩
  have e1 : x H i (-a) * x H j (-b) * (x H j b * x H i a) = 1 := by
    rw [mul_assoc, ← mul_assoc (x H j _)]; simp [γ.w843118 hi, γ.w843118 hj, v757584]
  refine ⟨x H i (-a) * x H j (-b) * (x H i a * x H j b), w341660 (fun _ _ a => a.1) ((γ.w546453 (S := S 1 1) (ν := ν)
    fun v a w b => k 1 1 0 0 v a w (z _ _ w b)).le ⟨((γ.w335191 hi _).mul (γ.w335191 hj _)).mul ((γ.w335191 hi _).mul (γ.w335191 hj _)), ?_⟩),
    by rw [← mul_assoc, mul_eq_one_comm.1 e1, one_mul]⟩
  rw [← e1, ← mul_sub, show x H i a * x H j b - x H j b * x H i a =
    (x H i a - 1) * (x H j b - 1) - (x H j b - 1) * (x H i a - 1) by noncomm_ring]
  refine w005267 (w680974 (w680974 (w358653 o (w005267 (P _) (z _ _))) (w358653 o (w005267 (Q _) (z _ _))) (k 0 0 0 0))
    (sub_mem (w680974 (P a) (Q b) (k 1 0 0 1)) (w680974 (Q b) (P a) (k 0 1 1 0))) (k 0 0 1 1)) fun v h => ⟨h, ?_⟩
  obtain ⟨p, q, rfl⟩ := h
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_zero]
  positivity
theorem w749008 (h2 : IsUnit (2 : R)) : H.K A = G H ⊤ A := by
  rw [G, T, U, ← Submonoid.closure_union, w555103.K]
  refine congrArg _ (Set.ext fun g => or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨i, a, b, c, h, d, rfl⟩
    exact ⟨i, a, trivial, b, c, by rw [x, ← h2.mul_left_cancel (d.trans (Ring.mul_inverse_cancel _ h2).symm)]⟩
  · rintro ⟨i, a, -, b, c, rfl⟩
    exact ⟨i, a, b, c, _, Ring.mul_inverse_cancel _ h2, rfl⟩

theorem w175995 : w243048 := fun n l H σ => by
  obtain ⟨c, c0, c1, c2⟩ := σ.w507285
  refine ⟨c, c0, fun Λ R _ A ok => ?_⟩
  have γ := c2 c le_rfl _ ok.v791575
  have γ' := c2 c le_rfl _ ok.unit'
  refine ⟨w749008 γ'.two, fun g h => ⟨γ'.w667625 h, w740360 γ.two h, (γ'.w086024 h).imp fun _ a => ⟨a.1, a.2.1⟩⟩, fun i hi =>
    ⟨γ'.w843118 hi, (σ.w224517 i).imp fun _ a => a.1, fun ν u a => w382173 ν u i a, fun j hj => ⟨fun e a ha b hb => ?_, fun e => ?_⟩⟩⟩
  · obtain ⟨y, h1, h2⟩ := γ.v473848 hi hj e ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨_, (w439268 A γ.two _).le ⟨y, h1, rfl⟩, ?_⟩
    have := congrArg A.subtype.mapMatrix h2
    simp only [map_mul, w124579 _ γ.two] at this
    exact this
  · obtain ⟨m, ν, d⟩ := σ.w255345 hi e
    exact ⟨m, ν, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 d.ne) (c1 d))), d.two,
      d.v122109 γ'.tow161820 (γ'.w255345 d)⟩

theorem w679642 (z : ℤ) (ν) (u : Rˣ) : H.w857491 (z • ν) u = H.w857491 ν (u ^ z) := by
  simp only [w555103.w857491, dotProduct_smul, smul_eq_mul, _root_.zpow_mul]
theorem w943659 (ν) (u : Rˣ) (c : ℕ) : H.w857491 ν u ^ c = H.w857491 ν (u ^ c) := by
  induction c with
  | zero => simp [w880083]
  | succ c ih => rw [pow_succ, ih, w019502, pow_succ]
theorem w753623.w268164 (γ : w753623 H R) (c : w129986 H i j m ν) (hi : H.wt i ∈ Ψ) (hj : H.wt j ∈ Ψ) (u : Rˣ) : H.w857491 ν u ∈ U H ⊤ Ψ := by
  obtain ⟨w, hw⟩ := (γ.w255345 c).exists_right_inv
  have := c.v122109 γ.tow161820 (γ.w255345 c) (w * (2 * u - 2)) 1 u (by rw [← mul_assoc, hw]; ring)
  generalize w * (2 * u - 2) = a at this
  rw [show H.w857491 ν u = x H j (-(1 * u⁻¹.1)) * (x H i a * x H j 1) * x H i (-(a * u⁻¹.1)) by
    simp only [this, ← mul_assoc, γ.w843118 c.v314753]; simp [mul_assoc, γ.w843118 c.v579514, v757584]]
  exact mul_mem (mul_mem (w676317 c.v314753 hj trivial) (mul_mem (w676317 c.v579514 hi trivial) (w676317 c.v314753 hj trivial))) (w676317 c.v579514 hi trivial)
theorem Std.w094945 (σ : Std H) : ∃ V : Matrix (Fin l) (Fin l) ℤ, V.det ≠ 0 ∧
    ∀ k, ∃ i j m, H.wt i = Pi.single k 1 ∧ w129986 H i j m (V k) := by
  choose s hs using σ.base.1
  choose j m V c using fun k => σ.w672810 (i := s k) (by simp [hs])
  refine ⟨of V, fun e => ?_, fun k => ⟨_, _, _, hs k, c k⟩⟩
  obtain ⟨v, v0, w573381⟩ := exists_vecMul_eq_zero_iff.2 e
  refine v0 (funext fun k => mul_left_cancel₀ (c k).v585129.ne' ?_)
  have : ∑ k', v k' * (2 * ∑ a, H.wt a ⬝ᵥ V k' * H.wt a k) = 2 * ∑ a, H.wt a ⬝ᵥ (v ᵥ* of V) * H.wt a k := by
    simp only [vecMul_eq_sum, dotProduct_sum, dotProduct_smul, Finset.mul_sum, Finset.sum_mul, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by show _ = 2 * (_ * _ ⬝ᵥ V _ * _); ring
  simp only [(c _).form, hs, w573381] at this
  simpa [Pi.single_apply, mul_comm] using this
theorem w011995 : w250134 := fun n l H σ => by
  obtain ⟨c, c0, -, c2⟩ := σ.w507285
  obtain ⟨V, v0, hV⟩ := σ.w094945
  have w915672 := Nat.le_mul_of_pos_right c (Int.natAbs_pos.2 v0)
  refine ⟨_, c0.trans_le w915672, fun _ R _ A ok => ?_⟩
  have γ := c2 _ w915672 _ ok.v791575
  have γ' := c2 _ w915672 _ ok.unit'
  refine ⟨fun g hg => w838960 (p := fun g => ∃ t ∈ T H A, ∃ e ∈ U H A Set.univ, g = t * e) ⟨1, one_mem _, 1, one_mem _, by simp⟩
    ?_ ?_ ((w749008 γ'.two).le hg), fun t ht => ?_⟩
  · rintro t ht _ - ⟨t', a, e, b, rfl⟩
    exact ⟨_, mul_mem ht a, e, b, (mul_assoc _ _ _).symm⟩
  · rintro i hi - a ha _ - ⟨t, b, e, d, rfl⟩
    obtain ⟨t', t1, t2, w823203⟩ := w296321 b
    refine ⟨t, b, _, mul_mem (w676317 (Ψ := Set.univ) hi trivial (mul_mem (w740360 γ.two (w202949 (Λ := ⊤) t1) i i) ha)) d, ?_⟩
    rw [← one_mul (x H i a), ← t2, mul_assoc t, w056392 t1, mul_assoc, mul_assoc, ← mul_assoc t', w823203, one_mul]
  obtain ⟨t, h, rfl⟩ := (w286868 A).ge ht
  refine (w439268 A γ.two _).le ⟨_, ?_, map_pow _ t _⟩
  clear ht
  induction h using Submonoid.closure_induction with
  | one => rw [one_pow]; exact one_mem _
  | mul a b ha hb h1 h2 =>
    obtain ⟨a, rfl⟩ := w358790 ha
    obtain ⟨b, rfl⟩ := w358790 hb
    rw [(commute_diagonal a b).mul_pow]; exact mul_mem h1 h2
  | mem t h =>
    obtain ⟨ν, u, -, -, rfl⟩ := h
    obtain ⟨e, he⟩ : V.det ∣ (V.det.natAbs : ℤ) := Int.dvd_natAbs.2 dvd_rfl
    rw [w943659, pow_mul, ← zpow_natCast, he, mul_comm, _root_.zpow_mul, ← w679642, ← vecMul_one ν, ← vecMul_smul, ← adjugate_mul,
      ← vecMul_vecMul, vecMul_eq_sum]
    generalize (u ^ c) ^ e = z
    refine Finset.sum_induction _ (fun ν => H.w857491 ν z ∈ U H ⊤ Set.univ) (fun a b c d => by rw [← w571527]; exact mul_mem c d)
      (by simp [w555103.w857491]) fun k _ => ?_
    obtain ⟨i, j, m, -, d⟩ := hV k
    rw [w679642]; exact γ.w268164 (Ψ := Set.univ) d trivial trivial _

end w581521.w476069

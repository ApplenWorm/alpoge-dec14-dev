import P.M59126

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.v169275.P
open w581521.w397618 Matrix Polynomial
open w581521.w397618.w534253 hiding X ext

variable {T : w534253} {m m' : T.w558391} {V : ValuationSubring ℂ} {p j l : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'} {y y' : κ}
theorem w446380 {a : m.A V ⊤} (h : T.v593690 j a.1) : w861256 r j (r a) := ⟨0, a, 1, (zero_add j).symm ▸ h, fun s x => by simp, by simp, by simp⟩
theorem w867178 (h : w861256 r j y) (h' : w861256 r l y') : w861256 r (j + l) (y * y') := by
  obtain ⟨⟨d, a, b, a1, a2, a3, w560602⟩, d', a', b', w747348, w583709, w462446, w810668⟩ := h, h'
  exact ⟨d + d', a * a', b * b', add_add_add_comm d j d' l ▸ w288762 a1 w747348, w288762 a2 w583709, by simp [a3, w462446], by
    rw [map_mul, map_mul, ← w560602, ← w810668]; ring⟩
theorem w917981 (h : w861256 r j y) (h' : w861256 r j y') : w861256 r j (y + y') := by
  obtain ⟨⟨d, a, b, a1, a2, a3, w560602⟩, d', a', b', w747348, w583709, w462446, w810668⟩ := h, h'
  exact ⟨d + d', a * b' + b * a', b * b', fun s x => by
    simp only [Subring.coe_add, Subring.coe_mul, map_add, map_mul, a1 s x, a2 s x, w747348 s x, w583709 s x]; ring, w288762 a2 w583709,
    by simp [a3, w462446], by simp only [map_add, map_mul, ← w560602, ← w810668]; ring⟩
theorem w466156 (n : ℤ) : w861256 r 0 n := map_intCast r n ▸ w446380 fun s x => by simp
theorem w949073 (h : w861256 r (l + j) y) (h' : w861256 r l y') : w861256 r j (y / y') := by
  obtain rfl | z := eq_or_ne y' 0
  · rw [div_zero, ← map_zero r]
    exact w446380 fun s x => by simp
  obtain ⟨⟨d, a, b, a1, a2, a3, w560602⟩, d', a', b', w747348, w583709, w462446, w810668⟩ := h, h'
  exact ⟨d + (d' + l), a * b', b * a', (show d + (l + j) + d' = d + (d' + l) + j by ring) ▸ w288762 a1 w583709, w288762 a2 w747348,
    by simp [a3, ← w810668, w462446, z], by rw [map_mul, map_mul, ← w560602, ← w810668]; field_simp⟩
theorem w116983 (h : w861256 r j y) (n : ℕ) : w861256 r (j * n) (y ^ n) :=
  n.rec (by simpa using w466156 1) fun n ih => by rw [pow_succ]; exact w867178 ih h
theorem w957960 {n : ℕ} {A : Matrix (Fin n) (Fin n) κ} (h : ∀ i j, w861256 r 0 (A i j)) : w861256 r 0 A.det := by
  rw [det_apply']
  exact Finset.sum_induction _ _ (fun _ _ => w917981) (by simpa using w466156 0) fun σ _ => w867178 (w466156 _)
    (Finset.prod_induction _ (w861256 r 0) (fun _ _ => w867178) (by simpa using w466156 1) fun i _ => h _ _)

theorem w413124 {f g : T.R} (h : T.v593690 (l + j) (f * g)) (h' : T.v593690 l g) (z : g ≠ 0) : T.v593690 j f := fun s x => by
  have : T.w868153 f = monomial j f := mul_right_cancel₀ (b := monomial l g) (by simpa) (by
    rw [monomial_mul_monomial, add_comm, ← w929262 h, ← w929262 h', map_mul])
  exact (w075451 f x s).symm.trans (by rw [this, eval₂_monomial, mul_comm]; rfl)
theorem w689833 (I : w529675 m) : T.v593690 (T.k * (T.n + 1) + 1) (m.J I) := by
  choose t ht using fun b : Fin T.n => (T.w101846 _).2 ⟨1, _, _, m.w617143 (I b.succ), m.w617143 (I 0), rfl⟩
  have e := m.jac I t ht
  rw [w907786] at e
  obtain ⟨d, f, g, f1, g1, q⟩ := (T.w101846 _).1 ⟨T.h * (of fun a b => T.d a (t b)).det ^ T.k, rfl⟩
  rw [q] at e
  obtain rfl | z := eq_or_ne g 0
  · rw [show m.J I = 0 by simpa using e]
    exact fun s x => by simp
  refine w413124 ?_ g1 z
  rw [w644635 (a₁ := m.J I * g) (a₂ := f * (m.z (I 0) ^ (T.k * (T.n + 1)) * T.ν)) (by
    have : T.ι g ≠ 0 := by simpa using z
    simp only [map_mul, map_pow, e]
    field_simp)]
  simpa using w288762 f1 (w288762 (w524589 (m.w617143 (I 0)) _) T.w450665.2)
theorem w654852 (c : m.κ →₀ ℕ) (I : w529675 m) : T.v593690 (c.degree + (1 + (T.k * (T.n + 1) + 1))) (v674267 m c I) :=
  w288762 (m.w037928 c) (w288762 (m.w617143 _) (w689833 I))
theorem w702390 (i : m.κ) : v536558 r (w470140 m V i) = monomial 1 (r (w470140 m V i)) := w167463 (m.w617143 i)

theorem lam (R : w583508 r) : ∃ Λ : κ →+* RatFunc κ, (∀ a, Λ (r a) = algebraMap _ _ (v536558 r a)) ∧
    ∀ j y, w861256 r j y ↔ Λ y = RatFunc.C y * RatFunc.X ^ j := by
  have i := IsFractionRing.injective κ[X] (RatFunc κ)
  obtain ⟨Λ, h⟩ := w397363 R ((algebraMap κ[X] (RatFunc κ)).comp (v536558 r)) fun a => ((map_eq_zero_iff _ i).trans
    ⟨fun z => by rw [← w963110, z, eval_zero], fun z => (w040173 R (z.trans (map_zero r).symm)).trans (map_zero _)⟩).trans (R.1 a)
  refine ⟨Λ, h, fun j y => ?_⟩
  obtain ⟨a, a', z, q⟩ := w348245 R y
  rw [← mul_left_inj' ((_root_.map_ne_zero Λ).2 z), ← map_mul, q, h, h, ← RatFunc.algebraMap_monomial, RingHom.comp_apply,
    RingHom.comp_apply, ← map_mul, i.eq_iff]
  exact ⟨fun d => (w770587 R).1 d a a' q, w981540 R z q⟩
theorem w499180 (R : w583508 r) {χ : κ' →+* κ} {N : ℕ} (g : w141995 r r' χ N) {y : κ'} (h : w861256 r' j y) : w861256 r j (χ y) := by
  obtain ⟨Λ, -, k⟩ := lam R
  have e : ∀ j (a : m'.A V ⊤), T.v593690 j a.1 → w861256 r j (χ (r' a)) := fun j a h => (k _ _).2 ((w122633 (f := (Λ.comp χ).comp r')
    (g := (eval₂RingHom (RatFunc.C.comp χ) RatFunc.X).comp (v536558 r')) (fun a c => by
      obtain ⟨b, w747348, w583709⟩ := g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩
      simpa [w167463 (w537502 c), w583709] using (k _ _).1 (w446380 (w537502 w747348)))
    (fun i => by simpa [w702390] using (k _ _).1 (g.1 i)) a).trans (by simp [w167463 h]))
  obtain ⟨d, a, b, a1, a2, a3, w560602⟩ := h
  rw [eq_div_of_mul_eq a3 w560602, map_div₀]
  exact w949073 (e _ a a1) (e _ b a2)
theorem w479638 {L : Type} [Field L] (χ : κ →+* L) (t : L) {O : Subring L} (c : ∀ a, a.1 ∈ T.w220534 V ⊤ → χ (r a) ∈ O)
    (z : ∀ i, χ (r (w470140 m V i)) * t ∈ O) (a : m.A V ⊤) : (v536558 r a).eval₂ χ t ∈ O := by
  obtain ⟨b, h, e⟩ := m.w349825 (S := (O.comap ((eval₂RingHom χ t).comp (v536558 r))).map (m.A V ⊤).subtype)
    (fun b k => ⟨⟨_, m.w320738 k⟩, by simpa [w167463 (a := ⟨_, m.w320738 k⟩) (w185959 b)] using c _ ⟨b, ⟨k, trivial⟩, rfl⟩, rfl⟩)
    (fun i => ⟨w470140 m V i, by simpa [w702390] using z i, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ h
theorem w261103 (G : w161820 m V p) (cp : m.w388782 V) {L : Type} [Field L] (χ : κ →+* L) (t : L) {O : ValuationSubring L}
    (c : ∀ a, a.1 ∈ T.w220534 V ⊤ → χ (r a) ∈ O) (z : ∀ i, χ (r (w470140 m V i)) * t ∈ O) (i : m.κ) (u : O.valuation (χ (r (w470140 m V i)) * t) = 1) :
    ∃ c ∈ m.χ, ∃ I, O.valuation ((v536558 r ⟨_, w705612 G c I⟩).eval₂ χ t) = 1 ∧
      O.valuation (χ (r ⟨_, v904923 G I⟩) * t ^ (T.k * (T.n + 1) + 1)) = 1 := by
  have s := w479638 (O := O.toSubring) χ t c z
  have h := w667821 G ((eval₂RingHom χ t).comp (v536558 r)) s
  obtain ⟨c₀, hc, k⟩ := h.2 i cp (by simpa [w702390] using u)
  obtain ⟨I, k⟩ := h.1 c₀ hc k
  have := (w078504 (s (⟨_, m.w583846 V c₀⟩ * w470140 m V (I 0))) (s ⟨_, v904923 G I⟩) (by
    rw [← eval₂_mul, ← map_mul, mul_assoc]; exact k)).2
  rw [w167463 (a := ⟨_, v904923 G I⟩) (w689833 I), eval₂_monomial] at this
  exact ⟨c₀, hc, I, k, this⟩
theorem w205784 (G : w161820 m V p) (R : w583508 r) : ∃ c ∈ m.χ, ∃ I, r ⟨_, w705612 G c I⟩ ≠ 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨w, u⟩ := g.w290733
  obtain ⟨c, hc, I, k⟩ := w196996 G u
  exact ⟨c, hc, I, fun z => ((u _).2.2 ((R.1 _).1 z)).ne k⟩
theorem w204140 (G : w161820 m V p) (c) (I : w529675 m) : r ⟨_, w705612 G c I⟩ = r ⟨_, m.w583846 V c⟩ * (r (w470140 m V (I 0)) * r ⟨_, v904923 G I⟩) := by
  rw [← map_mul, ← map_mul]; rfl

variable {c : m.κ →₀ ℕ} {I : w529675 m} {D : Fin (T.n + 1) → Derivation ℤ κ κ} (d : w927134 p r c I D)
include d
theorem w102136 {L : Type} [Field L] (χ : κ →+* L) (δ : Fin (T.n + 1) → Derivation ℤ L L) (u : Fin (T.n + 1) → κ) :
    (of fun i b => δ i (χ (u b))).det = (of fun i b => δ i (χ (r (w470140 m V (I b))))).det * χ (of fun i b => D i (u b)).det := by
  rw [χ.map_det, ← det_mul]
  exact congrArg det (Matrix.ext fun i b => d.span L χ ((δ i).toLinearMap.toAddMonoidHom.comp χ.toAddMonoidHom)
    (fun a b => (congrArg (δ i) (map_mul χ a b)).trans ((δ i).leibniz _ _)) (u b))
theorem w761915 {t : κ} (h : w861256 r 0 t) {u : Fin (T.n + 1) → κ} (h' : ∀ b, w861256 r 1 (u b)) :
    (of fun i b => D i (u b * t)).det = t ^ (T.n + 1) * (of fun i b => D i (u b)).det := by
  obtain rfl | z := eq_or_ne t 0
  · rw [zero_pow T.n.succ_ne_zero, zero_mul]
    exact det_eq_zero_of_row_eq_zero 0 fun j => by simp
  have e := det_one_add_replicateCol_mul_replicateRow (ι := Unit) (fun i => D i t / t) fun i => r (w470140 m V (I i))
  rw [dotProduct, Finset.sum_congr rfl fun i _ => mul_div_assoc' _ _ _, ← Finset.sum_div, d.w664255 0 t h, Nat.cast_zero, zero_mul,
    zero_div, add_zero] at e
  rw [← one_mul (det (of fun i b => D i (u b))), ← congrArg (· * _) e, ← det_mul, ← congrArg (t ^ ·) (Fintype.card_fin (T.n + 1)),
    ← det_smul, add_mul, one_mul, Matrix.mul_assoc]
  refine congrArg det (Matrix.ext fun i b => ?_)
  simp [mul_apply, d.w664255 1 _ (h' b)]
  field_simp
  ring
theorem w029119 (G : w161820 m V p) (R : w583508 r) (hc : c ∈ m.χ) (h0 : r ⟨_, w705612 G c I⟩ ≠ 0) (h : w861256 r (j + 1) y) (i : Fin (T.n + 1)) :
    w861256 r j (D i y) := by
  obtain ⟨Λ, k, e⟩ := lam R
  let : Differential κ := ⟨D i⟩
  have s : ∀ j (a : m.A V ⊤), T.v593690 j a.1 → RatFunc.C (D i (r a)) * RatFunc.X ^ j = RatFunc.X * Λ (D i (r a)) := fun j a h => by
    have := w400787 G R hc h0 Λ (.mk' (fun a => algebraMap _ _ (Differential.mapCoeffs (v536558 r a)) - RatFunc.X * Λ (D i (r a)))
      fun a b => by simp only [map_add]; ring) (fun a b => by
        simp only [AddMonoidHom.mk'_apply, map_mul, Derivation.leibniz, smul_eq_mul, map_add, k]; ring) (fun b => by
        have : D i (r (w470140 m V (I b))) = if i = b then 1 else 0 := congrFun₂ d.dual i b
        rw [AddMonoidHom.mk'_apply, w702390, Differential.mapCoeffs_monomial, show Differential.deriv _ = _ from this, this]
        split_ifs <;> simp) a
    rwa [AddMonoidHom.mk'_apply, w167463 h, Differential.mapCoeffs_monomial, RatFunc.algebraMap_monomial, sub_eq_zero] at this
  have w223984 := (e _ _).1 h
  obtain ⟨n, a, b, a1, a2, a3, w560602⟩ := h
  have s1 := s _ a a1
  simp only [← w560602, Derivation.leibniz, smul_eq_mul, map_add, map_mul, w223984, (e _ _).1 (w446380 a2)] at s1
  exact (e _ _).2 (mul_left_cancel₀ (mul_ne_zero ((_root_.map_ne_zero RatFunc.C).2 a3) (pow_ne_zero (n + 1) RatFunc.X_ne_zero)) (by
    linear_combination (RatFunc.C y * RatFunc.X ^ (j + 1)) * s _ b a2 - s1))

end w581521.v169275.P

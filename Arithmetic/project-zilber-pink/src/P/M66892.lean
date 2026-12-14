import P.M38479
import P.M94514
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.w413174
open Matrix w581521.L v011509
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {Λ Λ' : v574918 l} {ν μ ρ q q' : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' : w427199 n R} {ϖ : Rˣ}
variable (H R) in
structure w207723 : Prop where
  x : w753623 H R
  d : w112899 H R
theorem w207723.map (γ : w207723 H R) {R' : Type} [CommRing R'] (φ : R →+* R') : w207723 H R' := ⟨γ.x.map φ, γ.d.map φ⟩
theorem w207723.top (γ : w207723 H R) : w207723 H (⊤ : Subring R) := γ.map (Subring.topEquiv (R := R)).symm.toRingHom
theorem w424739 (h : g ∈ T H A) : g ∈ T H ⊤ := let ⟨u, _, e⟩ := w468405.1 h; e ▸ w954821 u
theorem w451870 : H.w857491 0 ϖ = 1 := by simp [w555103.w857491]
theorem w573136 (ν) (ϖ : Rˣ) : H.w857491 (-ν) ϖ * H.w857491 ν ϖ = 1 := mul_eq_one_comm.1 (w082909 ν ϖ)
theorem w026891 (a b : Fin l → ℤ) (g : w427199 n R) (i j) :
    (H.w857491 a ϖ * g * H.w857491 b ϖ) i j = g i j * (ϖ ^ (H.wt i ⬝ᵥ a + H.wt j ⬝ᵥ b)).1 := by
  rw [w555103.w857491, w555103.w857491, mul_diagonal, diagonal_mul, _root_.zpow_add, Units.val_mul]
  ring
theorem w435332 {Ψ} (h : g ∈ U H ⊤ Ψ) : H.w857491 (-ν) ϖ * g * H.w857491 ν ϖ ∈ U H ⊤ Ψ := by
  obtain ⟨y, a, b⟩ := w793776 (w821735 (-ν) ϖ) h
  rwa [b, mul_assoc, w573136, mul_one]
theorem v584265 (δ : w112899 H R) {u s u' a t a' : w427199 n R} (h1 : u ∈ w938593 H Λ ⊤ (-ρ)) (hm : w954675 H.L s)
    (h0 : s * w071842 H R 0 = w071842 H R 0 * s * w071842 H R 0) (h3 : u' ∈ w938593 H Λ ⊤ ρ) (w456038 : a ∈ w938593 H Λ ⊤ (-ρ)) (w475049 : t ∈ T H ⊤)
    (w303567 : a' ∈ w938593 H Λ ⊤ ρ) (e : u * s * u' = a * t * a') : u = a ∧ s = t ∧ u' = a' := by
  obtain ⟨b, w747348, w583709⟩ := w340419 δ.tow161820 w456038
  obtain ⟨c, c1, c2⟩ := w340419 δ.tow161820 h3
  have f : b * u * s = t * (a' * c) := by
    rw [← mul_one (b * u * s), ← c2, ← mul_assoc, mul_assoc b, mul_assoc b, e, ← mul_assoc, ← mul_assoc,
      mul_eq_one_comm.1 w583709, one_mul, mul_assoc]
  obtain rfl := δ.w118672 hm h0 (v011509.w202949 (Λ := Λ) w475049) (w115973 w475049) (mul_mem w747348 h1) (mul_mem w303567 c1) f
  obtain ⟨y, w223984, y2⟩ := w793776 w475049 (mul_mem w303567 c1)
  have us : IsUnit s := (v011509.w296321 w475049).elim fun _ h => IsUnit.of_mul_eq_one _ h.2
  obtain rfl : u = a := by
    rw [← one_mul u, ← w583709, mul_assoc, w653124 δ.tow161820 (us.mul_right_cancel (f.trans y2) ▸ w223984) (mul_mem w747348 h1), mul_one]
  exact ⟨rfl, rfl, ((IsUnit.of_mul_eq_one _ w583709).mul us).mul_left_cancel e⟩
theorem w927716 (γ : w161820 H R) (r : w682062 H Λ ρ) (h : g ∈ w938593 H Λ ⊤ ν) : ∃ u ∈ w938593 H Λ ⊤ (-ρ), ∃ u' ∈ w938593 H Λ ⊤ ρ, g = u * u' := by
  obtain ⟨s, a, -, b⟩ := w566256 (H := H) (v836415 Λ ν 0 ∩ {v | 0 < v ⬝ᵥ -ρ})
  obtain ⟨s', a', -, b'⟩ := w566256 (H := H) (v836415 Λ ν 0 ∩ {v | 0 < v ⬝ᵥ ρ})
  obtain ⟨y, ⟨-, rfl⟩, -⟩ := γ.v233583 (v674825 Λ) (s := s ++ s') (a.append a' fun i c c' => by
    have c1 : 0 < H.wt i ⬝ᵥ -ρ := ((b i).1 c).2
    have c2 : 0 < H.wt i ⬝ᵥ ρ := ((b' i).1 c').2
    rw [dotProduct_neg] at c1
    omega) (fun i => by
      rw [List.mem_append, b, b']
      refine ⟨fun c => c.elim And.left And.left, fun c => (r i (w123341 c) c.1).lt_or_gt.imp (fun d => ⟨c, ?_⟩) fun d => ⟨c, d⟩⟩
      rwa [Set.mem_setOf, dotProduct_neg, neg_pos]) ((w340474 γ).1 h)
  exact ⟨F H s y, w255173 fun i c => w747137 ((b i).1 c).1.1 ((b i).1 c).2 trivial, F H s' y,
    w255173 fun i c => w747137 ((b' i).1 c).1.1 ((b' i).1 c).2 trivial, by simp [F]⟩
theorem w731224 (γ : w161820 H R) (σ : Std H) {Z : Set (w427199 n R)} (w512847 : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a,
    ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z, x H i a * z = x H j b * z') (r : w682062 H Λ μ) (h : g ∈ U H ⊤ Λ) (h' : g' ∈ Z) :
    ∃ u ∈ w938593 H Λ ⊤ μ, ∃ z ∈ Z, g * g' = u * z := by
  have := w378753 (P := fun g => ∀ u ∈ w938593 H Λ (⊤ : Subring R) μ, ∀ z ∈ Z, ∃ u' ∈ w938593 H Λ (⊤ : Subring R) μ, ∃ z' ∈ Z,
      g * (u * z) = u' * z')
    (fun u a z b => ⟨u, a, z, b, one_mul _⟩) (fun i a b c _ u d z f => ?_) (fun a b pa pb u d z f => ?_) h 1 (one_mem _) g' h'
  · rwa [one_mul] at this
  · by_cases k : 0 < H.wt i ⬝ᵥ μ
    · exact ⟨_, mul_mem (w747137 (Λ := Λ) b k trivial) d, z, f, (mul_assoc _ _ _).symm⟩
    obtain ⟨u1, p1, w617143, p2, w042049⟩ := v516291 γ σ w512847 r.v480196 r d f
    rw [w042049, ← mul_assoc]
    exact v516291 γ σ w512847 r r.v480196 (mul_mem (w747137 (Λ := Λ) b (by have := r i a b; rw [dotProduct_neg]; omega) trivial) p1) p2
  · obtain ⟨u1, p1, w617143, p2, w042049⟩ := pb u d z f
    rw [mul_assoc, w042049]
    exact pa u1 p1 w617143 p2
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem w254000 (g : w427199 n R) (y) : φ.mapMatrix (ad H.L R (g *ᵥ y) * g) = ad H.L R' (g.map φ *ᵥ fun i => φ (y i)) * g.map φ := by
  rw [map_mul, v011509.w600122]
  exact congrArg (ad H.L R' · * _) (funext fun i => φ.map_mulVec g y i)
theorem w430027 (i : Function.Injective φ) (h : w954675 H.L (g.map φ)) : w954675 H.L g := fun y => map_injective i
  (show φ.mapMatrix _ = φ.mapMatrix _ by rw [w254000, ← h, map_mul, v011509.w600122]; rfl)
theorem w501362 (h : w954675 H.L g) : w954675 H.L (g.map φ) := w033987 fun i => by
  have := (congrArg φ.mapMatrix (h (Pi.single i 1))).trans (w254000 φ g _)
  rwa [map_mul, v011509.w600122, show (fun j => φ ((Pi.single i 1 : w295602 n R) j)) = Pi.single i 1 from
    funext fun j => by by_cases e : j = i <;> simp [e]] at this
variable (H Λ A ϖ) in
def w613442 (g : w427199 n R) (q : Fin l → ℤ) : Prop := ∃ e ∈ U H ⊤ Λ, ∃ t ∈ T H A, g = e * (t * H.w857491 q ϖ)
theorem w613442.mul (h : w613442 H Λ A ϖ g q) (h' : w613442 H Λ A ϖ g' q') : w613442 H Λ A ϖ (g * g') (q + q') := by
  obtain ⟨⟨e, a, t, b, rfl⟩, e', a', t', b', rfl⟩ := And.intro h h'
  obtain ⟨y, c, d⟩ := w793776 (mul_mem (w424739 b) (w821735 q ϖ)) a'
  refine ⟨_, mul_mem a c, _, mul_mem b b', ?_⟩
  rw [mul_assoc, ← mul_assoc _ e', d, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc _ t',
    w527531 (w821735 q ϖ) (w424739 b'), mul_assoc, w571527]
theorem w613442.w857491 (q) : w613442 H Λ A ϖ (H.w857491 q ϖ) q := ⟨1, one_mem _, 1, one_mem _, by simp⟩
theorem w613442.U (h : g ∈ U H ⊤ Λ) : w613442 H Λ A ϖ g 0 := ⟨g, h, 1, one_mem _, by simp [w451870]⟩
theorem w613442.w938593 (h : g ∈ w938593 H Λ ⊤ ν) : w613442 H Λ A ϖ g 0 := .U (v011509.w341660 h fun _ _ a => a.1)
theorem w613442.w061407 (h : w613442 H Λ A ϖ g 0) (h' : w613442 H Λ A ϖ g' q) : w613442 H Λ A ϖ (g * g') q := zero_add q ▸ h.mul h'
theorem w613442.w351944 (h : w613442 H Λ A ϖ g q) (h' : w613442 H Λ A ϖ g' 0) : w613442 H Λ A ϖ (g * g') q := add_zero q ▸ h.mul h'
theorem w613442.G (h : g ∈ G H Λ A) : w613442 H Λ A ϖ g 0 := v011509.w838960 (P := (w613442 H Λ A ϖ · 0))
  (fun u a => ⟨1, one_mem _, _, w468405.2 ⟨u, a, rfl⟩, by simp [w451870]⟩) (fun _ a b _ _ => .U (v011509.w676317 a b trivial))
  (fun _ _ => .w061407) h
theorem w613442.v509008 (h : w613442 H Λ A ϖ g q) : g ∈ w476069.G H Λ ⊤ :=
  let ⟨_, a, _, b, e⟩ := h; e ▸ mul_mem (w599672 a) (v011509.w202949 (mul_mem (w424739 b) (w821735 q ϖ)))
theorem w613442.v308409 (γ : w161820 H R) (h : w613442 H Λ A ϖ g q) (e : g * g' = 1) : w613442 H Λ A ϖ g' (-q) := by
  obtain ⟨u, a, t, b, rfl⟩ := h
  obtain ⟨u', a', f⟩ := w340419 γ a
  obtain ⟨t', b', f'⟩ := v011509.w296321 b
  rw [left_inv_eq_right_inv (mul_eq_one_comm.1 e) (w962140 f (w962140 f' (w082909 q ϖ)))]
  exact ((w613442.w857491 _).w351944 (.G (v011509.w202949 b'))).w351944 (.U a')
theorem w613442.mono (h : w613442 H Λ A ϖ g q) (k : ∀ i, H.wt i ∈ Λ → H.wt i ∈ Λ') : w613442 H Λ' A ϖ g q :=
  let ⟨u, a, b⟩ := h; ⟨u, v011509.w341660 a fun i _ => k i, b⟩
theorem w393722 (h : g ∈ G H Λ A) (k : ∀ i, H.wt i ∈ Λ → H.wt i ∈ Λ') : g ∈ G H Λ' A :=
  (sup_le_sup_left (w476069.w341660 fun i _ => k i) _ : T H A ⊔ U H A Λ ≤ T H A ⊔ U H A Λ') h
theorem w562119 {A' : Subring R'} (k : ∀ a ∈ A, φ a ∈ A') (h : g ∈ T H A) : g.map φ ∈ T H A' :=
  w935568 (M := (T H A').comap (φ.mapMatrix : w427199 n R →+* w427199 n R')) (fun ν u p q => show φ.mapMatrix _ ∈ T H A' from
    w956639 φ ν u ▸ w553200 ν (k _ p) (k _ q)) h
theorem w613442.map (h2 : IsUnit (2 : R)) {A' : Subring R'} (k : ∀ a ∈ A, φ a ∈ A') (h : w613442 H Λ A ϖ g q) :
    w613442 H Λ A' (Units.map φ ϖ) (g.map φ) q := by
  obtain ⟨u, a, t, b, rfl⟩ := h
  exact ⟨_, w600969 φ h2 a, _, w562119 φ k b, by rw [Matrix.map_mul, Matrix.map_mul, ← w956639]; rfl⟩
theorem w613442.v665726 {w778160 : Rˣ} (h : w613442 H Λ A ϖ g 0) : w613442 H Λ A w778160 g 0 := by simpa only [w613442, w451870] using h
end
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {g g' b : w427199 n K} (φ : w931262 O ϖ)
include φ
theorem w347221 (h : g ∈ T H ⊤) : ∃ q, ∃ t ∈ T H O.toSubring, g = t * H.w857491 q ϖ := by
  obtain ⟨v, -, rfl⟩ := w468405.1 h
  choose ν ε a b using fun s => φ.fac (v s)
  exact ⟨ν, _, w468405.2 ⟨ε, a, rfl⟩, by rw [w495937, w119666, mul_comm ε, show v = (fun s => ϖ ^ ν s) * ε from funext b]⟩
theorem w613442.ex (h : g ∈ w476069.G H Λ ⊤) : ∃ q, w613442 H Λ O.toSubring ϖ g q := v011509.w838960 (P := fun g => ∃ q, w613442 H Λ O.toSubring ϖ g q)
  (fun u _ => (w347221 φ (w954821 u)).imp fun _ ⟨t, a, e⟩ => ⟨1, one_mem _, t, a, by rw [e, one_mul]⟩)
  (fun _ a b _ _ => ⟨0, .U (v011509.w676317 a b trivial)⟩) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩) h
theorem w613442.w391106 (γ : w161820 H K) (h : g ∈ w476069.G H Λ ⊤) (e : g * g' = 1) (k : w613442 H Λ O.toSubring ϖ b q) :
    w613442 H Λ O.toSubring ϖ (g' * b * g) q := by
  obtain ⟨a, f⟩ := w613442.ex φ h
  simpa using ((f.v308409 γ e).mul k).mul f
theorem w465138 (σ : Std H) (h : ∀ i, (ϖ ^ (H.wt i ⬝ᵥ q)).1 ∈ O.toSubring) : q = 0 :=
  let ⟨a, b⟩ := box σ (B := 0) fun i => ((φ.pow _).1 (h i)).trans_eq (zero_add _).symm
  le_antisymm b a
variable (γ' : w207723 H O.toSubring)
include γ'
theorem w112274 (h : g ∈ w247045 H Λ ⊤) : ∃ q, ∃ s ∈ G H Λ O.toSubring, ∃ w, v174850 H w s ∧ g = H.w857491 q ϖ * s := by
  have γ := γ'.map O.toSubring.subtype
  obtain ⟨a, w, b, ω, c, d⟩ := h
  obtain ⟨s, s1, w', s2, w624511⟩ := w762491 γ'.x c
  obtain rfl : w' = w := AddEquiv.ext fun v => (w624511 v).trans (d v).symm
  obtain ⟨t, t1, rfl⟩ := γ.d.v687809 γ.top.d.two a (w515524 le_top s1) b s2
  obtain ⟨q, t, t2, rfl⟩ := w347221 φ t1
  obtain ⟨μ, e⟩ := v757872 w' q
  have m : v174850 H w' (s * t) := s2.mul (w115973 t2)
  exact ⟨μ, _, mul_mem s1 (v011509.w202949 t2), w', m, by rw [← mul_assoc, m.w857491 e]⟩
theorem w837185 (h : w613442 H Λ O.toSubring ϖ g q) (h' : w613442 H Λ O.toSubring ϖ g q') : q - q' ∈ w230289 H Λ := by
  have γ := (γ'.d.map O.toSubring.subtype).tow161820
  have σ := γ'.d.w739279
  have r : w682062 H Λ 1 := w546576 σ
  obtain ⟨g', -, e⟩ := w086024 γ h.v509008
  obtain ⟨u, a, t, b, f⟩ := h'.mul (h.v308409 γ e)
  obtain ⟨Z, mZ⟩ : ∃ Z : Set (w427199 n K), ∀ z, z ∈ Z ↔ ∃ q ∈ w230289 H Λ, ∃ k ∈ G H Λ O.toSubring, z = H.w857491 q ϖ * k :=
    ⟨_, fun _ => Iff.rfl⟩
  have w512847 : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a, ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z,
      x H i a * z = x H j b * z' := fun i j hi w456038 e a z hz => by
    obtain ⟨q, hq, k, hk, rfl⟩ := (mZ z).1 hz
    rw [← mul_assoc, ← Units.mul_inv_cancel_left (ϖ ^ (H.wt i ⬝ᵥ q)) a, ← w382173]
    generalize (ϖ ^ (H.wt i ⬝ᵥ q))⁻¹.1 * a = a
    by_cases ha : a ∈ O
    · exact ⟨0, _, (mZ _).2 ⟨q, hq, _, mul_mem (v011509.w808477 hi w456038 (show a ∈ O.toSubring from ha)) hk, rfl⟩, by
        rw [v757584, one_mul, mul_assoc]⟩
    obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => ha (z ▸ zero_mem O)
    obtain ⟨m, ρ, b, c, k', w475049, f⟩ := γ'.d.v388146 hi w456038 e a ha
    obtain ⟨s, ε, p, rfl⟩ := φ.fac a
    refine ⟨(ϖ ^ (H.wt j ⬝ᵥ q)).1 * b, _, (mZ _).2 ⟨_, add_mem hq (zsmul_mem (v405338.v054026 ⟨i, j, m, c, w456038⟩) s), _,
      mul_mem (mul_mem (v011509.w202949 (w553200 ρ p.1 p.2)) w475049) hk, rfl⟩, ?_⟩
    rw [f, ← w571527, w679642, ← w019502]
    simp only [← mul_assoc, w382173]
  obtain ⟨y, w223984, z, hz, y2⟩ := w731224 γ σ w512847 r a ((mZ t).2 ⟨0, zero_mem _, t, v011509.w202949 b, by rw [w451870, one_mul]⟩)
  obtain ⟨s, s1, k, w456038, rfl⟩ := (mZ z).1 hz
  obtain ⟨k', w475049, w303567⟩ := w086024 γ w456038
  rw [e, ← mul_assoc, y2, ← mul_assoc] at f
  have f2 : H.w857491 (q' + -q) ϖ * y * H.w857491 s ϖ = k' := left_inv_eq_right_inv (by
    rw [mul_assoc (H.w857491 _ ϖ), mul_assoc (H.w857491 _ ϖ)]
    exact mul_eq_one_comm.1 f.symm) w303567
  have := w465138 φ σ (q := q' + -q + s) fun i => by
    have := v011509.w740360 γ'.d.two w475049 i i
    rwa [← f2, w026891, w336119 γ w223984, one_mul, ← dotProduct_add] at this
  rwa [show q - q' = s by rw [eq_neg_of_add_eq_zero_right this]; abel]
omit φ γ'
theorem w541907 (γ : w207723 H K) {F : Type} [Field F] (ι : K →+* F) (h : g.map ι ∈ G H Λ ⊤) : g ∈ G H Λ ⊤ := by
  have δ := γ.map ι
  have r : w682062 H Λ 1 := w546576 γ.d.w739279
  obtain ⟨u, a, s, ⟨s1, w, s2, ω, w624511, w886459⟩, u', c, e⟩ := δ.d.w948444 r r h
  obtain ⟨μ, hμ⟩ := v757872 w.symm 1
  obtain ⟨y, w223984, y2⟩ := w378753 (P := fun u => ∃ y ∈ w938593 H Λ ⊤ μ, u * s = s * y) ⟨1, one_mem _, by simp⟩ (fun i p q a _ => by
    obtain ⟨i', d, e1, -, e2, w694113⟩ := s2.pass δ.d.tow161820 s1 p q.1
    exact ⟨_, w747137 e2 (by rw [e1, hμ]; exact q.2) trivial, w694113 a⟩)
    (fun _ _ ⟨y, p, q⟩ ⟨y', p', q'⟩ => ⟨_, mul_mem p p', by rw [mul_assoc, q', ← mul_assoc, q, mul_assoc]⟩) a
  obtain ⟨v, v1, v', v2, rfl⟩ := w927716 δ.d.tow161820 r w223984
  obtain ⟨k, w456038, w', w475049, w303567⟩ := γ.x.w413819 w624511
  obtain rfl : w' = w := AddEquiv.ext fun v => (LinearMap.congr_fun w303567 v).trans (w886459 v).symm
  obtain ⟨t, t1, rfl⟩ := δ.d.v687809 δ.top.d.two s1 (w147120 ι γ.d.two (fun _ _ => trivial) w456038) s2
    fun i j f => (congrArg ι (w475049 i j f)).trans ι.map_zero
  obtain ⟨k', w824431, w353047⟩ := w086024 γ.d.tow161820 w456038
  obtain ⟨z, w617143, w020316⟩ := w793776 t1 v1
  rw [← one_mul g, ← w353047, mul_assoc]
  refine mul_mem w456038 ?_
  have f : (k' * g).map ι = z * t * (v' * u') := by
    rw [Matrix.map_mul, e, y2, ← w020316]
    simp only [← mul_assoc, ← Matrix.map_mul, mul_eq_one_comm.1 w353047, Matrix.map_one _ ι.map_zero ι.map_one, one_mul]
  have f1 : (k' * g).map ι ∈ G H Λ ⊤ := f ▸ mul_mem (mul_mem (v011509.w828747 w617143) (v011509.w202949 t1)) (v011509.w828747 (mul_mem v2 c))
  generalize k' * g = g at f f1
  obtain ⟨g', g1, g2⟩ := w086024 δ.d.tow161820 f1
  have u0 : g * g⁻¹ = 1 := mul_nonsing_inv _ (Ne.isUnit fun z => (isUnit_det_of_right_inverse g2).ne_zero
    ((ι.map_det g).symm.trans (by rw [z, map_zero])))
  obtain rfl : g' = g⁻¹.map ι := left_inv_eq_right_inv (mul_eq_one_comm.1 g2) (by
    rw [← Matrix.map_mul, u0, Matrix.map_one _ ι.map_zero ι.map_one])
  obtain ⟨d, rfl⟩ := w358790 t1
  obtain ⟨a, a1, a', a2, m, m1, rfl, w066881⟩ := γ.x.w641148 (ν := 1) (w430027 ι ι.injective (w165530 δ.d.tow161820 f1)) u0
    (fun i j k => (map_eq_zero ι).1 (w433694 f1 i j k)) (fun i j k => (map_eq_zero ι).1 (w433694 g1 i j k)) (Ne.isUnit fun z0 =>
      (δ.d.tow161820.w765248 w617143 (mul_mem v2 c) ((v011509.w296321 t1).elim fun _ h => IsUnit.of_mul_eq_one _ h.2) fun i j k =>
        diagonal_apply_ne _ fun e => k (by rw [e])).ne_zero (by rw [← f]; exact (w765631 ι g).symm.trans (by rw [z0, map_zero])))
  rw [Matrix.map_mul, Matrix.map_mul] at f
  have := (v584265 δ.d (w600969 ι γ.d.two a1) (w501362 ι m1.2) (Matrix.ext fun i j => by
    rw [w071842, mul_diagonal, mul_diagonal, diagonal_mul]
    split_ifs with p q
    · rw [one_mul]
    · rw [map_apply, w066881 i j (by
        rw [p, zero_dotProduct, Int.sign_zero, Ne, Int.sign_eq_zero_iff_zero]
        exact w546576 (Λ := ⊤) γ.d.w739279 i q trivial), map_zero, mul_zero]
    all_goals rw [mul_zero, mul_zero]) (w600969 ι γ.d.two a2) w617143 t1 (mul_mem v2 c) f).2.1
  exact mul_mem (mul_mem (v011509.w828747 a1) (v011509.w202949 (γ.d.tor m1.2 m1.1.exists_right_inv.choose_spec (fun i j k =>
    (map_eq_zero ι).1 ((w536605 this i j).trans (w361759 (Set.mem_singleton _) d i j k))) fun _ => trivial))) (v011509.w828747 a2)
theorem w566004 : w380013.w164138 := fun _ _ _ σ => σ.w858857.imp fun c h => ⟨h.1, fun _ K _ _ _ ι ok _ =>
  w541907 ⟨(h.2 c le_rfl K ok.unit').1, (h.2 c le_rfl K ok.unit').2⟩ ι⟩
end w581521.w476069.w413174

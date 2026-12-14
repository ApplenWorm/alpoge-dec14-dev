module
public import P.M67789
public import P.M98814
public import P.M16532

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {s : w119141} {R S : Type} [CommRing R] [CommRing S]

theorem w119141.w640541 (s : w119141) (η : s.w114624) : 0 < s.w044206 η := by
  rcases η with c | v
  · simp [w119141.w044206]
  · simpa [w119141.w044206] using s.β.d_pos

theorem w119141.w365779 (s : w119141) (η : s.w114624) : s.σ.w095456 * s.w044206 η < s.w252263 := by
  have hd := s.β.d_pos
  rcases η with c | v
  · simp only [w119141.w044206, w119141.w252263, Sum.elim_inl, mul_one]
    have := Nat.mul_le_mul_left s.σ.w095456 hd
    omega
  · simp [w119141.w044206, w119141.w252263]

namespace w201712

variable (b : w201712 s R) (f : R →+* S)

theorem w034425 (c : s.σ.Γ) : (b.w560990 f).w399135 c = (b.w399135 c).map (mapRingHom f) :=
  v088177.w009146 f b.core c

theorem w376797 (c : s.σ.Γ) (t : s.σ.w380327) : (b.w560990 f).w136368 c t = (b.w136368 c t).map (mapRingHom f) :=
  v088177.w415323 f b.core c t

theorem w985313 (i : Fin s.β.r) : (b.w560990 f).v080867 i = f (b.v080867 i) := rfl

theorem w552609 (q : w483981 (Fin s.β.r)) : (b.w560990 f).v455516 q = f (b.v455516 q) := by
  simp only [v455516, w985313, map_mul, map_sub]
  rfl

theorem w139093 (η : s.w114624) : (b.w560990 f).w418377 η = (b.w418377 η).map f := by
  rcases η with c | v
  · simp [w418377]
  · simp only [w418377, Sum.elim_inr]
    exact w609803.w926879 f b.branch

theorem w697110 (η : s.w114624) : (b.w560990 f).v903378 η = f (b.v903378 η) := by
  rcases η with c | v
  · simp [v903378]
  · rfl

theorem w922829 (η : s.w114624) : (b.w560990 f).v200100 η = f (b.v200100 η) := by
  rcases η with c | v
  · simp [v200100]
  · simp only [v200100, Sum.elim_inr, w985313, map_sub]

theorem w435722 (η : s.w114624) : (b.w560990 f).w774887 η = f (b.w774887 η) := by
  rcases η with c | v
  · simp [w774887]
  · rfl

theorem w459281 (η : s.w114624) : (b.w560990 f).w393044 η = (b.w393044 η).map f := by
  simp only [w393044, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, w435722,
    w139093, w697110]

theorem w833425 (η : s.w114624) :
    (b.w560990 f).w611455 η = (b.w611455 η).map (mapRingHom f) := by
  rcases η with c | v
  · simp only [w611455, w034425, derivative_map, Polynomial.map_pow]
  · have hr : (b.w560990 f).v455516 = fun q => f (b.v455516 q) := funext (w552609 b f)
    simp only [w611455, hr, w654586, w459281, Polynomial.map_C, coe_mapRingHom,
      Polynomial.map_comp]

theorem w797512 (sc : w852238 s.σ.g → R) (η : s.w114624) :
    (b.w560990 f).v761929 (fun i => f (sc i)) η = (b.v761929 sc η).w560990 f := by
  simp only [v761929, w390194.w560990, w034425, w139093, w697110, w922829,
    w435722, w390194.mk.injEq, true_and]
  refine ⟨rfl, funext fun c => ?_, trivial⟩
  rcases c with i | _ | _
  · simp [w376797, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
    rfl
  · simp [Polynomial.map_mul, Polynomial.map_C]
  · simp [w833425, Polynomial.map_mul, Polynomial.map_C]

theorem w800191 (sc : w852238 s.σ.g → R) (η : s.w114624) : (b.v761929 sc η).w393044 = b.w393044 η := rfl

theorem w082576 {T : Type} [CommRing T] (g : S →+* T) : (b.w560990 f).w560990 g = b.w560990 (g.comp f) := by
  simp only [w560990, RingHom.comp_apply, Polynomial.map_map, mapRingHom_comp]

theorem w941847 (c : s.σ.Γ) : w829881 s.σ.w095456 (b.w399135 c) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, by simp [Subsingleton.elim (b.w399135 c) 0]⟩
  · exact w597581 (v088177.w024196 _ _) (v088177.w724366 _ _)

theorem w593839 (η : s.w114624) : w829881 (s.w044206 η) (b.w418377 η) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, by simp [Subsingleton.elim (b.w418377 η) 0]⟩
  rcases η with c | v
  · exact w597581 monic_X (by simp [w418377, w119141.w044206])
  · exact w597581 (w609803.w312038 _) (w609803.w291900 _)

theorem w621400 : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ b' : w201712 s A, b'.w560990 A.subtype = b := by
  refine ⟨Set.range b.core ∪ Set.range b.branch ∪
      Set.range (fun p : Σ k : v413650 s.σ.g, Fin (w406514 s.σ.g k.1) × v126896 (k.1 * s.σ.w095456 ^ 2) =>
        b.left p.1 p.2.1 p.2.2) ∪ {b.U, b.w622650, b.q, b.w389306} ∪
      ⋃ η, w344380 (b.w810337 η) ∪ w270035 (b.denom η) ∪ w270035 (b.w647359 η), ?_, fun A hA => ?_⟩
  · exact ((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.toFinite _)).union (Set.finite_iUnion fun η =>
        ((w199974 _).union (w917452 _)).union (w917452 _))
  choose cof w473490 using fun η => w550396 (A := A) (q := b.w810337 η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inl hx)⟩))
  choose den hden using fun η => w844128 (A := A) (q := b.denom η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inr hx)⟩))
  choose w644784 hwit using fun η => w844128 (A := A) (q := b.w647359 η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inr hx⟩))
  refine ⟨⟨fun l => ⟨b.core l, hA (Or.inl (Or.inl (Or.inl (Or.inl ⟨l, rfl⟩))))⟩,
    fun l => ⟨b.branch l, hA (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))))⟩,
    fun k a c => ⟨b.left k a c, hA (Or.inl (Or.inl (Or.inr ⟨⟨k, a, c⟩, rfl⟩)))⟩,
    ⟨b.U, hA (Or.inl (Or.inr (Or.inl rfl)))⟩, ⟨b.w622650, hA (Or.inl (Or.inr (Or.inr (Or.inl rfl))))⟩,
    ⟨b.q, hA (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩,
    ⟨b.w389306, hA (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩, cof, den, w644784, b.w144115⟩, ?_⟩
  simp only [w560990, w473490, hden, hwit]
  rfl

variable {b}

theorem w322866 (h : w609803.v782116 b.branch b.core) (sc : w852238 s.σ.g → R) (η : s.w114624) :
    (b.v761929 sc η).w169095 s.σ.w095456 (s.w044206 η) := by
  refine ⟨b.w941847 _, b.w593839 η, ?_⟩
  rcases η with c | v
  · simp [v761929, v200100, w774887]
  · exact h.inverse _ _ (Ne.symm v.2.1)

private theorem w338217 (η : s.w114624) :
    (b.w810337 η * (derivative (b.w399135 (s.w702092 η)) ^ s.σ.w095456 * C (derivative (b.w418377 η))) -
      C (C (b.v200100 η)) * b.w611455 η * C ((b.denom η).comp (b.w393044 η))).map (mapRingHom f) =
    (b.w560990 f).w810337 η * (derivative ((b.w560990 f).w399135 (s.w702092 η)) ^ s.σ.w095456 *
      C (derivative ((b.w560990 f).w418377 η))) - C (C ((b.w560990 f).v200100 η)) * (b.w560990 f).w611455 η *
      C (((b.w560990 f).denom η).comp ((b.w560990 f).w393044 η)) := by
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, coe_mapRingHom,
    derivative_map, w034425, w139093, w922829, w833425, w459281,
    Polynomial.map_comp]
  rfl

theorem w776169.map (h : b.w776169) : (b.w560990 f).w776169 := by
  refine ⟨h.core.map f, h.branch.map f, fun k => (h.independent k).map f, ?_, ?_, fun η => (h.nonzero η).map f,
    fun η => ?_⟩
  · change f b.U * f b.w622650 = 1
    rw [← map_mul, h.w640317, map_one]
  · change f b.q * f b.w389306 = 1
    rw [← map_mul, h.w673934, map_one]
  · have := Polynomial.map_dvd (mapRingHom f) (h.w810337 η)
    rw [w338217, ← w034425] at this
    exact this

private theorem w592666 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)]
    {f : ∀ o, R →+* T o} (hf : w265536 f) :
    ∃ o : {r : R // r ≠ 0} → Ω, w265536 fun r => f (o r) := by
  have hex : ∀ r : {r : R // r ≠ 0}, ∃ o, f o r.1 ≠ 0 := fun r =>
    not_forall.1 fun hr => r.2 (hf _ hr)
  choose o ho using hex
  refine ⟨o, fun r hr => ?_⟩
  by_contra h0
  exact ho ⟨r, h0⟩ (hr ⟨r, h0⟩)

theorem w776169.w164136 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : w265536 f) (h : ∀ o, (b.w560990 (f o)).w776169) : b.w776169 := by
  obtain ⟨o, ho⟩ := w592666 hf
  refine ⟨?_, ?_, fun k => ?_, ?_, ?_, fun η => ?_, fun η => ?_⟩
  · exact (v088177.w385011 (ι := s.σ.w420227) id).w164136 _ ho (x := b.core) fun r => (h (o r)).core
  · exact (w609803.w026592 (ι := s.σ.w420227 ⊕ s.β.w204133) Sum.inl Sum.inr).w164136 _ ho
      (x := Sum.elim b.core b.branch) fun r => (h (o r)).branch
  · exact (v088177.w530695 (ι := s.σ.w420227 ⊕ Fin (w406514 s.σ.g k.1) × v126896 (k.1 * s.σ.w095456 ^ 2))
      (fun a => s.basis ⟨k, a⟩) Sum.inl fun a q => Sum.inr (a, q)).w164136 _ ho
      (x := Sum.elim b.core fun p => b.left k p.1 p.2) fun r => (h (o r)).independent k
  · refine hf.eq fun o => ?_
    rw [map_mul, map_one]
    exact (h o).w640317
  · refine hf.eq fun o => ?_
    rw [map_mul, map_one]
    exact (h o).w673934
  · exact hf.w730560 fun o => (h o).nonzero η
  · refine hf.polynomial.v375454 (v088177.w024196 _ _) fun o => ?_
    rw [w338217, ← w034425]
    exact (h o).w810337 η

end w201712

end w439130.w250134

module

public import P.M17296
public import P.M41085

@[expose] public section

noncomputable section
namespace w357961.w080701
open v747052 w904492 Matrix
variable {K : Type} [Field K] {M : w322504.{0} K} {O : M.Sub Unit}

namespace w067741
variable (G : w067741 M) (h : ∀ i, Stab (G.π i) O)

def v687809 : w067741 (w904492.v728589 ⊤ O le_top) where
  π i := w627422 O ⟨G.π i, h i⟩
  idem i := by rw [← map_mul]; exact congrArg _ (Subtype.ext (G.idem i))
  w775305 i j hij := by rw [← map_mul, ← map_zero (w627422 O)]; exact congrArg _ (Subtype.ext (G.w775305 i j hij))
  total := by simp only [w207598, ← w146296, G.total, w746122]
  sq := G.sq.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (w322504.w847496 _)) fun i =>
    mul_le_mul_of_nonneg_left (by rw [w207598]; exact w209937 _) (sq_nonneg _)

theorem w482779 (i : ℤ) : (G.v687809 h).π i = w627422 O ⟨G.π i, h i⟩ := rfl

theorem w168225 (i : ℤ) : (G.v687809 h).v494659 i = v163401 ⊤ O le_top Unit (G.v494659 i) := by
  simp only [v494659, w482779, w207598, w146296]

theorem w874989 (i : ℤ) : (G.v687809 h).v269580 i = v163401 ⊤ O le_top Unit (G.v269580 i) := by
  simp only [v269580, w482779, w207598, w146296]

theorem w542653 (φ : ℤ → K) (hφ : Stab (G.v688623 φ) O) : w627422 O ⟨G.v688623 φ, hφ⟩ = (G.v687809 h).v688623 φ := by
  refine (G.v687809 h).w061948 fun i => ?_
  rw [w984951, w482779, ← map_mul, ← map_smul]
  exact congrArg _ (Subtype.ext (G.w984951 φ i))

theorem w245596 {n : ℕ} (h₁ : G.v494659 n ≤ O) (h₂ : G.v269580 (-n) ≤ O) : (G.v687809 h).w083006 n := by
  rintro i (hi | hi)
  · exact w422001 ((G.w537744 (s := Set.Iio _) hi).trans h₂)
  · exact w422001 ((G.w537744 (s := Set.Ici _) hi).trans h₁)
end w067741

namespace w968921
variable {S : w968921 M} {T : M.Sub Unit}

theorem v240138.w508958 (h : S.v240138 T) (α : K) : Stab (S.u α) T := S.w326896.w006465 h.1 (fun l => (h.2 l).1) α

theorem v240138.w189732 (h : S.v240138 T) (β : K) : Stab (S.v β) T := S.w263446.w006465 h.1 (fun l => (h.2 l).2) β

def v687809 (S : w968921 M) (h : S.v240138 O) : w968921 (w904492.v728589 ⊤ O le_top) where
  tow067741 := S.tow067741.v687809 h.1
  U l := w627422 O ⟨S.U l, (h.2 l).1⟩
  V l := w627422 O ⟨S.V l, (h.2 l).2⟩
  u α := w627422 O ⟨S.u α, h.w508958 α⟩
  v β := w627422 O ⟨S.v β, h.w189732 β⟩
  U_zero := (congrArg _ (Subtype.ext S.U_zero)).trans (map_one _)
  w912828 := (congrArg _ (Subtype.ext S.w912828)).trans (map_one _)
  w575865 i l := by
    simp only [w067741.w482779, ← map_mul]
    exact congrArg _ (Subtype.ext (S.w575865 i l))
  w405853 i l := by
    simp only [w067741.w482779, ← map_mul]
    exact congrArg _ (Subtype.ext (S.w405853 i l))
  w357999 α i l := by
    simp only [w067741.w482779, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.w357999 α i l))
  w764601 α i j hij := by
    simp only [w067741.w482779, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.w764601 α i j hij))).trans (map_zero _)
  w728165 β i l := by
    simp only [w067741.w482779, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.w728165 β i l))
  w317336 β i j hij := by
    simp only [w067741.w482779, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.w317336 β i j hij))).trans (map_zero _)
  w405770 α β := (congrArg _ (Subtype.ext (S.w405770 α β))).trans (map_mul _ _ _)
  w315343 α β := (congrArg _ (Subtype.ext (S.w315343 α β))).trans (map_mul _ _ _)
  join i := by
    rw [w067741.w168225, w067741.w874989, w579259, w579259]
    exact congrArg _ (S.join i)

theorem v240138.v687809 (h : S.v240138 O) (hT : S.v240138 T) : (S.v687809 h).v240138 (v163401 ⊤ O le_top Unit T) :=
  ⟨fun i => Stab.w199037 (hT.1 i), fun l => ⟨Stab.w199037 (hT.2 l).1, Stab.w199037 (hT.2 l).2⟩⟩
end w968921

namespace w366606
variable (S : w366606 M) (h : S.v240138 O) (hρ : ∀ g, Stab (S.ρ g).1 O)

def w933667 : SpecialLinearGroup (Fin 2) K →* w852413 O :=
  ((Units.coeHom _).comp S.ρ).codRestrict (w852413 O) hρ

def v687809 : w366606 (w904492.v728589 ⊤ O le_top) where
  tow968921 := S.tow968921.v687809 h
  ρ := ((w627422 O).toRingHom.toMonoidHom.comp (S.w933667 hρ)).toHomUnits
  w800359 α := congrArg (w627422 O) (Subtype.ext (S.w800359 α))
  w565457 β := congrArg (w627422 O) (Subtype.ext (S.w565457 β))
  w177433 t := (congrArg (w627422 O) (Subtype.ext (S.w177433 t))).trans
    (S.tow067741.w542653 h.1 _ (S.w177433 t ▸ hρ (w812066 t)))

theorem w274278 (s : OnePoint K) : (S.v687809 h hρ).w132972 s = w346158 ⊤ O le_top (S.w132972 s) := by
  refine w560912.ext (funext fun a => ?_)
  rw [w132972, w440119, w346158, w023178.w120855, w132972, w440119]
  exact (congrArg _ (S.tow067741.w168225 h.1 _)).trans (w579259 (S.w933667 hρ (w543479 s)) _)
end w366606
end w357961.w080701

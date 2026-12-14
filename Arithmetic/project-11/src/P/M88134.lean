import P.M92893
section

noncomputable section
namespace w403962.w560503
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def w654190 (g : w111218 N q (w818331 N t)) (k : Fin N) (b : Fin (N - 1)) : w813276 N q d (w818331 N t) :=
  .inr (.inr (.inr (.inl (g, k, b))))

def w887179 (M : ℤ) : WittVector p (w080701.w702044 p) := Ring.inverse ((M : WittVector p
    (w080701.w702044 p)) ^ w818331 N t)

def w700831 (M : ℤ) (i : Fin d) (g : w111218 N q (w818331 N t)) (a : Fin (N - 1) → WittVector p
    (w080701.w702044 p)) :
    w300491 p (Fin (N + 1)) (v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
        1) :=
  Fin.cases (motive := fun _ => WittVector p (v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) ×
      Fin d => w907265 N q t + 1))
    (w317477 p _ (w080701.w702044 p) (w549288.u g, i)) fun k =>
    ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) ×
        Fin d => w907265 N q t + 1)
      (w887179 p N t M * a b) * w317477 p _ (w080701.w702044 p) (w549288.y' g k b, i)

def w050026 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (M : ℤ)
    (i : Fin d) (g : w111218 N q (w818331 N t)) (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) :
    w300491 p (Fin N) (v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) :=
  w300491.map (ev (w080701.w702044 p) (fun _ : Fin (N + 1) => w907265 N q t + 1) (w700831 p N q d t M i g
      a)).toRingHom
    (w300491.map (ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1)
        (w486480 p (w080701.w702044 p) (w907265 N q t) N fun k => (g.2 k : ℕ))).toRingHom
      (w258180 p (w080701.w702044 p) (w907265 N q t) N (w784456 p N q d σ B i g.1)))

def w869240 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (M : ℤ)
    (i : Fin d) (g : w111218 N q (w818331 N t)) (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) :
    w300491 p (Fin N) (v129527 (w080701.w702044 p) fun _ : w813276 N q d (w818331 N t) × Fin d => w907265 N q t + 1) :=
  fun j => ∑ k, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w813276 N q d
      (w818331 N t) × Fin d => w907265 N q t + 1)
      (w784456 p N q d σ B i g.1 j k * w887179 p N t M) *
    ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w813276 N q d (w818331 N t)
        × Fin d => w907265 N q t + 1)
      (a b) * w317477 p _ (w080701.w702044 p) (w654190 N q d t g k b, i)

def w896612 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) (g : w111218 N q (w818331 N t))
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) :
    w300491 p (Fin N) (v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) :=
  w300491.map (ev (w080701.w702044 p) (fun _ : w813276 N q d (w818331 N t) × Fin d => w907265 N q t + 1)
      (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1))).toRingHom
    (w869240 p N q d t σ B M i g a)
end

end w403962.w560503

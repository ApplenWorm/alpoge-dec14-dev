import P.M23768

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial w439130

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def w261161 (g : Fin q) (k : Fin N) (b : Fin (N - 1)) : w291855 N q d :=
  .inr (.inr (.inr (.inl (g, k, b))))

def w909249 (M : ℤ) : WittVector p (w080701.w702044 p) :=
  Ring.inverse ((M : WittVector p (w080701.w702044 p)) ^ w362988 N q t)

def w111473 (M : ℤ) (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) :
    w300491 p (Fin N) (v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1) := fun k =>
    ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d =>
        w401937 N q t + 1)
      (w909249 p N q t M * a b) * w317477 p _ (w080701.w702044 p) (w295913.y' g k b, i)

def w545571 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) :
    w300491 p (Fin N) (v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1) :=
  w300491.map (ev (w080701.w702044 p) (fun _ : Fin N => w401937 N q t + 1) fun k =>
      w317477 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (w295913.u g k, i) ^ w362988 N q t *
        w111473 p N q d t M i g a k).toRingHom
    (w258180 p (w080701.w702044 p) (w401937 N q t) N (w634090 p N q d σ B i g))

def w011266 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) :
    w300491 p (Fin N) (v129527 (w080701.w702044 p) fun _ : w291855 N q d × Fin d => w401937 N q t + 1) :=
  fun j => ∑ k, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ :
      w291855 N q d × Fin d => w401937 N q t + 1)
      (w634090 p N q d σ B i g j k * w909249 p N q t M) *
    ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w291855 N q d × Fin d =>
        w401937 N q t + 1)
      (a b) * w317477 p _ (w080701.w702044 p) (w261161 N q d g k b, i)

def w413976 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) :
    w300491 p (Fin N) (v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1) :=
  w300491.map (ev (w080701.w702044 p) (fun _ : w291855 N q d × Fin d => w401937 N q t + 1)
      (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1))).toRingHom
    (w011266 p N q d t σ B M i g a)
end

end w403962.w560503.w338905

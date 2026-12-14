module
public import P.M33057
public import P.M72055

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w900374

open Classical in
def w628546 {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) : OnePoint K :=
  if f (g 0 0) = 0 then OnePoint.infty else ((-(f (g 0 1)) / f (g 0 0) : K) : OnePoint K)

theorem w311738 {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) :
    f (g 0 0) * (w904492.v749107 (w628546 f g)).1 + f (g 0 1) * (w904492.v749107 (w628546 f g)).2 = 0 := by
  unfold w628546
  split_ifs with h
  · simp [w904492.v749107, h]
  · simp only [w904492.v749107, OnePoint.elim_some]
    field_simp
    ring

theorem w281356 {K : Type} [Field K] (f : 𝓞 L →+* K) {g h : Matrix (Fin 2) (Fin 2) (𝓞 L)} {x : K × K}
    (hx : x ≠ 0) (hg : f (g 0 0) * x.1 + f (g 0 1) * x.2 = 0) (hh : f (h 0 0) * x.1 + f (h 0 1) * x.2 = 0) :
    f (g 0 0 * h 0 1 - g 0 1 * h 0 0) = 0 := by
  rw [map_sub, map_mul, map_mul]
  have h1 : (f (g 0 0) * f (h 0 1) - f (g 0 1) * f (h 0 0)) * x.1 = 0 := by
    linear_combination f (h 0 1) * hg - f (g 0 1) * hh
  have h2 : (f (g 0 0) * f (h 0 1) - f (g 0 1) * f (h 0 0)) * x.2 = 0 := by
    linear_combination f (g 0 0) * hh - f (h 0 0) * hg
  by_contra w713276
  apply hx
  ext
  · exact (mul_eq_zero.1 h1).resolve_left w713276
  · exact (mul_eq_zero.1 h2).resolve_left w713276

theorem w229613 {k : ℕ} {w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)}
    (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0) :
    Function.Injective fun v => w628546 (algebraMap (𝓞 L) L) (w858857 v) := by
  intro v v' w920957
  by_contra w713276
  apply hap w713276
  have hw := w311738 (algebraMap (𝓞 L) L) (w858857 v')
  rw [← show w628546 (algebraMap (𝓞 L) L) (w858857 v) = w628546 (algebraMap (𝓞 L) L) (w858857 v') from w920957] at hw
  have := w281356 (algebraMap (𝓞 L) L) (w904492.w420380 _) (w311738 _ (w858857 v)) hw
  exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 L) L)).1 this

end w900374

end w883580.Field.v690086

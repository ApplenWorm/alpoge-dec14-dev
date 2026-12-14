module
public import P.M90683
public import P.M94945

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NumberField
namespace w883580.Field
open w357961

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w277835 (p : v921748 L) : p.1.v113605.IsPrime := RingHom.ker_isPrime p.1.ι

def w762389 {P : Nat.Primes} (hP : w767388 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (w999793 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    h.w018710 P 𝔓 :=
  (w018710.v221347 h hP 𝔓 w999793).some

def w125661 (p : v921748 L) : h.w018710 p.1.P p.1.v113605 :=
  haveI := w277835 p
  h.w762389 p.2 p.1.v113605 (w575112 p.1.ι)

def w726129 (p : v921748 L) : v640539 L (𝓞 L) h.W.M p.1.P p.1.v113605 :=
  h.w398937 p (h.w125661 p).w963359 (h.w125661 p).ε (h.w125661 p).hε (h.w125661 p).w316566 (h.w125661 p).hε0 (h.w125661 p).hu
    (h.w125661 p).hu' (h.w125661 p).hcard

def w202508 (p : v921748 L) : w507421 (h.w726129 p) p.1.ι (h.A.res p.1.P).M :=
  h.w915798 p (h.w125661 p).w963359 (h.w125661 p).ε (h.w125661 p).hε (h.w125661 p).w316566 (h.w125661 p).hε0 (h.w125661 p).hu
    (h.w125661 p).hu' (h.w125661 p).hcard

end Ext

end w883580.Field

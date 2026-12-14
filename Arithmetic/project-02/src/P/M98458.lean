module
public import P.M70769
public import P.M25117
public import P.M20197

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

structure w478571 {σ : v088177} {k : Type} [Field k] [IsAlgClosed k] (x : σ.w420227 → k) : Type 1 where
  K : Type
  [field : Field K]
  [algebra : Algebra k K]
  [fn : w523590 k K]
  ξ : K
  υ : K
  w630916 : v088177.w847755 x ξ υ

attribute [instance] w478571.field w478571.algebra w478571.fn

variable {k : Type} [Field k] [IsAlgClosed k]

instance {σ : v088177} {x : σ.w420227 → k} (C : w478571 x) (p : ℕ) [CharP k p] : CharP C.K p :=
  charP_of_injective_algebraMap (algebraMap k C.K).injective p

theorem v088177.Core.w821605 {σ : v088177} {x : σ.w420227 → k} (h : v088177.Core x)
    (hk : w368040 k σ.w095456) : Nonempty (w478571 x) := by
  obtain ⟨K, _, _, _, ξ, υ, hc⟩ := h.w973904 hk
  exact ⟨{ K := K, ξ := ξ, υ := υ, w630916 := h.w630916 hk hc }⟩

theorem w966102 (k : Type) [Field k] {p c : ℕ} [CharP k p] (h : c < p) : w368040 k c := by
  intro i hi hic h0
  rw [CharP.cast_eq_zero_iff k p] at h0
  have := Nat.le_of_dvd hi h0
  omega

namespace w201712

variable {s : w119141} (b : w201712 s k) (C : w478571 b.core)

def w056143 (i : w962455 s.σ.g) : C.K :=
  s.σ.w000012 C.ξ C.υ (v088177.w399135 b.core) (v088177.w872776 b.core) (s.basis i)

abbrev w612997 (c : s.σ.Γ) : C.K := s.σ.w940468 C.ξ C.υ (v088177.w399135 b.core) (v088177.w872776 b.core) c

abbrev w202729 (c : s.σ.Γ) : C.K := s.σ.w225255 C.ξ C.υ (v088177.w399135 b.core) (v088177.w872776 b.core) c

def w384502 (η : s.w114624) : C.K := aeval (b.w612997 C (s.w702092 η)) (b.w393044 η)

def w906116 (η : s.w114624) : C.K :=
  aevalAeval (b.w612997 C (s.w702092 η)) (b.w202729 C (s.w702092 η)) (b.w611455 η)

def w116414 (sc : w852238 s.σ.g → k) (η : s.w114624) : w852238 s.σ.g → C.K :=
  (b.v761929 sc η).v080867 (b.w612997 C (s.w702092 η)) (b.w202729 C (s.w702092 η))

abbrev w822831 : C.K := aeval C.ξ (w609803.w270279 b.branch)

theorem w605801 : w903725 k C.ξ :=
  C.w630916.tov420879.w915059.w761204.2.1

theorem w508246 : 2 ≤ w236986 k C.K :=
  C.w630916.w858492 ▸ s.σ.two_le

theorem w717078 (c : s.σ.Γ) : w309741 (b.w612997 C c) (b.w202729 C c) (b.w399135 c) :=
  (C.w630916.w667821 c).w284285

theorem w340678 (c : s.σ.Γ) : aevalAeval (b.w612997 C c) (b.w202729 C c) (derivative (b.w399135 c)) ≠ 0 :=
  (b.w717078 C c).w417036.2 (C.w630916.w667821 c).w346957

theorem w778985 (i : w962455 s.σ.g) : b.w056143 C i ∈ w943667 k C.ξ i.1.1 := by
  have hm := C.w630916.mem (s.basis i)
  rw [s.w028586 i] at hm
  exact hm

theorem w092715 (c : s.σ.Γ) (i : w962455 s.σ.g) :
    aevalAeval (b.w612997 C c) (b.w202729 C c) (b.w136368 c (s.basis i)) * w093574 k C.ξ (b.w612997 C c) ^ i.1.1 =
      b.w056143 C i *
        aevalAeval (b.w612997 C c) (b.w202729 C c) (derivative (b.w399135 c)) ^ (i.1.1 * s.σ.w095456) := by
  have w573381 := C.w630916.value c (s.basis i)
  rw [s.w028586 i] at w573381
  have h0 := b.w340678 C c
  simp only [w056143, w573381, v088177.w598524, w916766]
  field_simp

theorem w857466 (sc : w852238 s.σ.g → k) (η : s.w114624) :
    b.w116414 C sc η (.inr true) = algebraMap k C.K (sc (.inr true)) * b.w906116 C η :=
  w203847

variable {b} (hb : b.w776169)
include hb

private theorem w710624 (w : v413650 s.σ.g) :
    (LinearIndependent k fun a => b.w056143 C ⟨w, a⟩) ∧
      Submodule.span k (Set.range fun a => b.w056143 C ⟨w, a⟩) = w943667 k C.ξ w.1 :=
  C.w630916.v469795 (hb.independent w) (by have := (Finset.mem_Icc.1 w.2).1; omega)
    (fun a => s.w028586 ⟨w, a⟩) (Fintype.card_fin _)

theorem w776169.w617933 (w : v413650 s.σ.g) :
    w943667 k C.ξ w.1 ≤ Submodule.span k (Set.range fun a => b.w056143 C ⟨w, a⟩) :=
  (w710624 C hb w).2.ge

theorem w776169.w885518 (i : w962455 s.σ.g) : b.w056143 C i ≠ 0 := by
  obtain ⟨w, a⟩ := i
  exact (w710624 C hb w).1.ne_zero a

theorem w776169.w646933 (η : s.w114624) : w903725 k (b.w384502 C η) := by
  have hX := (C.w630916.w667821 (s.w702092 η)).w346957
  refine (w646193 hX).2 ?_
  exact hb.w043227 (b.w717078 C _) (b.w340678 C _)
    (by rw [w853243 hX]; exact one_ne_zero)

theorem w776169.w988359 (η : s.w114624) : b.w906116 C η ≠ 0 :=
  hb.w313070 (b.w717078 C _) (b.w340678 C _)

theorem w776169.w811234 (sc : w852238 s.σ.g → k) (η : s.w114624) (i : w962455 s.σ.g) :
    b.w116414 C sc η (.inl i) * w093574 k C.ξ (b.w384502 C η) ^ i.1.1 =
      algebraMap k C.K (sc (.inl i)) * b.w056143 C i * b.w906116 C η ^ i.1.1 :=
  hb.w615707 (b.w717078 C _) (b.w340678 C _) (w093574 k C.ξ) i
    (b.w092715 C _ i)

theorem w776169.w462940 {sc : w852238 s.σ.g → k} {η : s.w114624}
    {t : w130153 (w852238 s.σ.g) s.w252263 k} (ht : t.w009652 (b.v761929 sc η) s.σ.w095456 (s.w044206 η)) :
    t.w165908 (b.w384502 C η) (b.w116414 C sc η) :=
  hb.w765667 (b.w717078 C _) ht

theorem w776169.w409720 : s.β.w565711 C.ξ
    (s.σ.w000012 C.ξ C.υ (v088177.w399135 b.core) (v088177.w872776 b.core)) (w609803.w270279 b.branch)
    b.v080867 :=
  hb.branch.w409720 C.w630916

theorem w776169.w095178 (v : v189202 (Fin s.β.r)) : b.w384502 C (.inr v) =
    (b.w822831 C - algebraMap k C.K (b.v080867 v.1.2.1)) / algebraMap k C.K (b.v080867 v.1.2.2 - b.v080867 v.1.2.1) := by
  have hx : b.w612997 C (s.w702092 (.inr v)) = C.ξ := C.w630916.w598979
  rw [w384502, hx, w695494 hb.branch]

theorem w776169.w402340 (v : v189202 (Fin s.β.r)) :
    b.w906116 C (.inr v) = aeval (b.w384502 C (.inr v)) (w473284 (v370472.w252216 b.v080867) v) := by
  rw [w906116, w453918, w844330 hb.branch, w384502]

end w201712

end w439130.w250134

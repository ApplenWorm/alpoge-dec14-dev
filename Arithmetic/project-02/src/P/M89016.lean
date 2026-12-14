import P.M40050

noncomputable section

namespace w439130.w902588.v581810

open scoped Classical

namespace w532234

variable {L : Type} [Field L] (S : w753444 L)

theorem w098650 (g : ∀ i, w877358 L (S.K i) × ℕ → L) (h : ∀ i, (Function.support (g i)).Finite) :
    (Function.support fun x : S.w931005 × ℕ => g x.1.1 (x.1.2, x.2)).Finite := by
  refine (Set.finite_iUnion fun i => (h i).image fun p => ((⟨i, p.1⟩ : S.w931005), p.2)).subset ?_
  rintro ⟨⟨i, P⟩, m⟩ hx
  exact Set.mem_iUnion.2 ⟨i, ⟨(P, m), hx, rfl⟩⟩

def v625225 (i : S.ι) (v : S.w931005 × ℕ →₀ L) : w877358 L (S.K i) × ℕ →₀ L :=
  Finsupp.comapDomain (fun p : w877358 L (S.K i) × ℕ => ((⟨i, p.1⟩ : S.w931005), p.2)) v
    (fun a _ b _ h => by simp_all [Prod.ext_iff])

end w532234

open w532234 in
theorem w632198 : w894844 := by
  intro hcs L _ S n z hz
  have h := fun i => hcs L (S.K i) (S.X i) n (fun P => z ⟨i, P⟩) (fun P => hz ⟨i, P⟩)
  choose Y hc hG w920755 hT using h
  let Z : w911996 L (∀ i, S.K i) S.w931005 :=
    { c := fun β j => (Y β.1).c β.2 j ∘ₗ LinearMap.proj β.1
      t := fun β j => Pi.single β.1 ((Y β.1).t β.2 j)
      fin := fun f => w098650 S (fun i p => (Y i).c p.1 (w571971 p.2) (f i)) fun i => (Y i).fin (f i)
      dual := fun β i j => by simpa using (Y β.1).dual β.2 i j }
  have w512847 : ∀ β j f, Z.c β j f = (Y β.1).c β.2 j (f β.1) := fun _ _ _ => rfl
  have w808668 : ∀ β i f, Z.G β i f ↔ (Y β.1).G β.2 i (f β.1) := fun _ _ _ => Iff.rfl
  refine ⟨Z, fun β i q => hc β.1 β.2 i (q β.1), fun β i q => (w808668 β i q).trans (hG β.1 β.2 i (q β.1)),
    fun Q v => ?_, fun f => ?_⟩
  · choose q hq using fun i => w920755 i (Q i) (v625225 S i v)
    exact ⟨q, fun ⟨⟨i, P⟩, m⟩ hy => hq i (P, m) hy⟩
  · choose T w857782 w944431 using fun i => hT i (f i)
    choose D N hB using fun i => (w944431 i).w173384
    refine ⟨LinearMap.pi fun i => T i ∘ₗ LinearMap.proj i, fun q => funext fun i => w857782 i (q i), ?_⟩
    refine ⟨⟨Finset.univ.sigma D, Finset.univ.sup N, fun β i g hg => ?_, fun β hβ g hg => ?_⟩,
      fun β j l => ?_, w098650 S _ fun i => (w944431 i).fin⟩
    · have hle : N β.1 ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ _)
      intro l hl
      exact (hB β.1).1 β.2 i (g β.1) hg l (by omega)
    · exact (hB β.1).2 β.2 (by simpa using hβ) (g β.1) hg
    · obtain ⟨i, P⟩ := β
      have ht : Z.t ⟨i, P⟩ l i = (Y i).t P l := by simp [Z]
      simpa [w911996.m, w512847, ht] using (w944431 i).entry P j l

end w439130.w902588.v581810

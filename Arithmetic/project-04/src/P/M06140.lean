module

public import P.M64361
import P.M93578
import P.M98070

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace w357961
open w903466 w322504

namespace w915910
variable {m : w915910 v642603} {J : w473935 v642603} {Δ : ℕ → w473935 v642603} (w513829 : m.v892800 J) (h : w887255 w142571.v818032 J Δ)
  {M : w322504.{0} ℚ} {F : w142571 v642603 → M.F} (r : v208099 w142571.v818032 J M F)
include w513829 h r

theorem v892800.w293097 {I I' : Finset v642603} (hd : Disjoint I I') (hI : I.Nonempty) (hI' : I'.Nonempty)
    {ι κ : Type} [Fintype ι] [Fintype κ] {S : M.Sub ι} {T : M.Sub κ} (hS : v747052.v968609 (w127576 w142571.v818032 F I) ι S)
    (hT : v747052.v968609 (w127576 w142571.v818032 F I') κ T) : w553964 (M := M) (S.w668941 T) = w553964 S * w553964 T := by
  have B : ∀ n : ℕ, w392780 (m.w395860 I) (m.w395860 I') (m.top I) (m.top I') n (1 / (n + 1)) := fun n =>
    (w683562 m.mass (m.prod.v255836 hd) (v747052.w192405 _) (v747052.w192405 _) (m.w751546 I)
      (m.w751546 I') (m.w319030 I) (m.w319030 I') (m.w845842 hI) (m.w845842 hI') n (by positivity)).some
  let Q : w142571 v642603 → Prop := fun x => x.w892331 I ∨ x.w892331 I'
  have chain : ∀ {x : w142571 v642603} {I₀}, x.w892331 I₀ → ∀ᶠ n : ℕ in atTop, (x.lift (n : ℝ≥0) I₀).v887503 :=
    fun hx => tendsto_natCast_atTop_atTop.eventually hx.w284666
  refine w137246 (l := atTop) (U := fun n => w647159 Q (approx (B n))) (V := w647159 Q F)
    (r.w103269 w982588 h atTop Q (fun x hx => hx.elim (⟨I, ·⟩) (⟨I', ·⟩)) (.inl w142571.w413883)
      (fun n => (B n).N) (fun n => (B n).mass) (fun n => approx (B n)) (fun n => w851108 (B n))
      (w513829.v216107 hd B))
    (fun n => (B n).closed) (fun n => (B n).closed') (fun n => (B n).indep)
    (p := fun a => a.1.1.w892331 I) (p' := fun a => a.1.1.w892331 I')
    (fun a ha => (chain ha).mono fun n hn => w964770 (B n) ha hn a.2)
    (fun a ha => (chain ha).mono fun n hn => w242515 (B n) hd ha hn a.2) (hS.mono ?_) (hT.mono ?_)
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inl hx⟩, a), hx⟩, rfl⟩
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inr hx⟩, a), hx⟩, rfl⟩

theorem v892800.w903551 : w313321 w142571.v818032 F := by
  intro I I' hd ι κ _ _ S T hS hT
  have : Infinite v642603 := inferInstanceAs (Infinite (ℕ × ℕ))
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (I ∪ I')
  obtain ⟨n', hn'⟩ := Infinite.exists_notMem_finset (insert n (I ∪ I'))
  have w609506 : ∀ (I : Finset v642603) (n : v642603), ∀ U ∈ w127576 w142571.v818032 F I,
      v747052.v968609 (w127576 w142571.v818032 F (insert n I)) Unit U := by
    rintro I n _ ⟨x, a, hx, hI, rfl⟩
    exact .gen ⟨x, a, hx, hI.v426630 (Finset.subset_insert n I), rfl⟩
  refine w513829.w293097 h r ?_ (Finset.insert_nonempty n I) (Finset.insert_nonempty n' I')
    (hS.mono (w609506 I n)) (hT.mono (w609506 I' n'))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hn hn'
  simp [hd, hn.2, hn'.1, hn'.2.1]

end w915910
end w357961

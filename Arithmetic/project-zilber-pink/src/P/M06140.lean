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
    Classical.choice <| w683562 m.mass (m.prod.v255836 hd) (v747052.w192405 _) (v747052.w192405 _)
      (m.w751546 I) (m.w751546 I') (m.w319030 I) (m.w319030 I') (m.w845842 hI) (m.w845842 hI') n
      (by positivity)
  refine w137246 (l := atTop) (p := fun a => a.1.1.w892331 I) (p' := fun a => a.1.1.w892331 I')
    (fun w => r.w103269 w982588 h atTop (fun x => x.w892331 I ∨ x.w892331 I')
      (fun x hx => hx.elim (fun hx => ⟨I, hx⟩) (fun hx => ⟨I', hx⟩)) (.inl w142571.w413883)
      (fun n => (B n).N) (fun n => (B n).mass) (fun n => approx (B n)) (fun n => w851108 (B n))
      (fun s hs => w513829.v216107 hd B s hs) w)
    (fun n => (B n).closed) (fun n => (B n).closed') (fun n => (B n).indep) ?_ ?_ ?_ ?_
  · rintro ⟨⟨x, -⟩, b⟩ (hx : x.w892331 I)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hx.w284666] with n hn
    exact w964770 (B n) hx (by simpa using hn) b
  · rintro ⟨⟨x, -⟩, b⟩ (hx : x.w892331 I')
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hx.w284666] with n hn
    exact w242515 (B n) hd hx (by simpa using hn) b
  · refine v747052.v968609.mono ?_ hS
    rintro _ ⟨x, b, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inl hx⟩, b), hx⟩, rfl⟩
  · refine v747052.v968609.mono ?_ hT
    rintro _ ⟨x, b, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inr hx⟩, b), hx⟩, rfl⟩

theorem v892800.w903551 : w313321 w142571.v818032 F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨a, ha⟩ : ∃ a : v642603, a ∉ I ∪ I' := Infinite.exists_notMem_finset (α := ℕ × ℕ) _
  obtain ⟨b, hb⟩ : ∃ b : v642603, b ∉ insert a (I ∪ I') := Infinite.exists_notMem_finset (α := ℕ × ℕ) _
  have up : ∀ {K : Finset v642603} (c : v642603) {μ : Type} [Fintype μ] {X : M.Sub μ},
      v747052.v968609 (w127576 w142571.v818032 F K) μ X → v747052.v968609 (w127576 w142571.v818032 F (insert c K)) μ X :=
    fun c => v747052.v968609.mono <| by
      rintro _ ⟨x, t, hx, hK, rfl⟩
      exact .gen ⟨x, t, hx, hK.v426630 (Finset.subset_insert c _), rfl⟩
  refine v892800.w293097 w513829 h r ?_ (Finset.insert_nonempty a I) (Finset.insert_nonempty b I')
    (up a hS) (up b hT)
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at ha hb
  rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.mem_insert, not_or]
  exact ⟨⟨Ne.symm hb.1, ha.2⟩, hb.2.1, hd⟩

end w915910
end w357961

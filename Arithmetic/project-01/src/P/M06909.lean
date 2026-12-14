import P.M94968
import P.M90824
set_option autoImplicit false
namespace w675311.w776185
open Filter Topology
theorem w726276 : w237326 → w580170 → w650347 → w120820 → w071837 := by
  intro w088230 w224134 fd w552813 B _ _ _ A _ _ _ n O N θ θ' m s hs v w
  have L := fun t (ht : t ∈ O) => (w224134 A n (N t)).2.2.1 (m.w779923 t ht)
  have W := fun t (ht : t ∈ O) u => (L t ht).2.2.2.2.2.2.1 _ (m.wt t ht u).1
  choose G _ g1 g2 using fun k => w552813 B A O (fun t => w392085 n k (N t)) θ θ' m.isOpen (fun t ht => w456837.w511031 (L t ht).1 le_rfl) (fd B A n O N θ θ' m k) s hs
  have d : ∀ k u, fderiv ℂ (G (k + 1)) s u = θ s u * v780494 n k (N s) := fun k u => (g1 (k + 1) u).trans (w456837.w683382 (L s hs).1 (W s hs u).1 (W s hs u).2.1 k)
  have c : ∀ k, ContDiffAt ℂ 2 (G k) s := fun k => by
    obtain ⟨U, h, o, b⟩ := eventually_nhds_iff.1 (g2 k)
    exact ((w088230 B A (G k) U o fun t ht => (h t ht).1.differentiableWithinAt).contDiffAt (o.mem_nhds b)).of_le (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))
  have q : ∀ k u u', θ s u * v780494 n (k + 1) (N s) * (θ s u' * v780494 n k (N s)) = θ s u * θ s u' * v780494 n k (N s) := fun k u u' => by
    rw [mul_assoc, ← mul_assoc (v780494 n (k + 1) (N s)), (W s hs u').2.1 k, mul_assoc, (L s hs).1, if_pos rfl, mul_assoc]
  have e : ∀ k, θ s v * θ s w * v780494 n k (N s) = θ s w * θ s v * v780494 n k (N s) := fun k => by
    rw [← q, ← q, ← d, ← d, ← d, ← d]
    refine w456837.sym (c _) (g2 _).self_of_nhds.1 ?_ v w
    filter_upwards [m.isOpen.mem_nhds hs, g2 (k + 1), g2 (k + 1 + 1)] with t ht a b u
    have x : w392085 n (k + 1 + 1) (N t) * fderiv ℂ (G (k + 1)) t u = fderiv ℂ (G (k + 1)) t u :=
      w456837.w319538 (L t ht).1 (W t ht u).1 (W t ht u).2.1 (k + 1) a.2.2.1 (a.2.2.2.2.2 u)
    exact (congrArg (G (k + 1 + 1) t * ·) x).symm.trans (((mul_assoc _ _ _).symm.trans (congrArg (· * _) b.2.1)).trans x)
  have o : ∑ j ∈ Finset.range (n + 1), v780494 n j (N s) = 1 := (L s hs).2.2.1
  show θ s v * θ s w = θ s w * θ s v
  rw [← mul_one (θ s v * θ s w), ← mul_one (θ s w * θ s v), ← o, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => e k
end w675311.w776185

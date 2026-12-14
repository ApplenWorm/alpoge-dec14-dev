import P.M00897
import P.M26148
import P.M57244

set_option autoImplicit false
noncomputable section
namespace w258468.w067974.V
open IntermediateField GT w955610 Set w803620 w803620.w475470
open Fintype (card)
theorem v905798 (w676138 : w803620.w846000) (pow : w803620.w896348) (vec : w803620.w226204) (w190975 : w803620.w224932) : w803620.w189009 fun k Ω R _ _ _ _ _ r ψ => w909576 Ω R → ∀ s ≥ r + 4, w225957 k Ω R (Fin s × Fin r) fun L _ _ _ _ ι =>
    Algebra.IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) L := by
  classical
  intro k Ω R _ _ _ _ _ _ _ _ fg ge r ψ w448229 gt s hs L _ _ _ _ ι w857491
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨w575353, li, top⟩ := w448229
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R fg ge L (Fin s × Fin r) ι w857491
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin s × Fin r) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    nlinarith)
  obtain ⟨A, dA, -, hA⟩ := (w190975 k Ω R fg ge r ψ ⟨w575353, li, top⟩ (Fin s) L ι w857491).2.2 (by rw [Fintype.card_fin]; omega) e
  choose c ν hν hc using hA
  obtain ⟨t, w684822, tb⟩ := w580646 _ top
  have w785716 : t.Finite := (Set.finite_range fun p : Fin r × Fin r => ψ p.1 / ψ p.2).subset fun a h => let ⟨i, j, q⟩ := w684822 h; ⟨(i, j), q.symm⟩
  have := w785716.fintype
  choose u u' hu using fun a : t => w684822 a.2
  obtain ⟨D, hD, -⟩ := (w676138 Ω R fg t _ tb).1
  have w012213 : ((↑) : t → R) = fun a => ψ (u a) / ψ (u' a) := funext hu
  have n0 : ∀ i, ψ i ≠ 0 := li.ne_zero
  have key : ∀ δ : Derivation Ω L L, (∀ a ∈ Φ k ψ ι, δ a = 0) → ∀ a, δ a = 0 := fun δ h a => by
    have z := v537254 ψ ⟨0, w575353⟩ n0 ι ((Fin.castLEEmb (by omega)).prodMap (Function.Embedding.refl _)) ind u u' D (w012213 ▸ tb) (fun a b => by rw [← hu]; exact hD.dual a b)
      (fun B μ δ' h' => vec Ω R r ψ B μ δ' gt ge li top h') δ (A.map δ * A⁻¹ :) (fun z => δ (c z) / c z)
      fun z => v957874 δ A dA (ι z ∘ ψ) (c z) (ν z) (fun a => h _ (hν z a)) (hc z) fun q => by
        have := congrFun (hc z) ⟨0, w575353⟩
        rw [q, zero_smul] at this
        exact (map_ne_zero (ι z)).2 (n0 _) this
    have le : ⨆ i, (ι i).fieldRange ≤ (w732350 (AlgHom.id Ω L) δ).w595371 := iSup_le fun i _ ⟨b, hb⟩ => hb ▸ z i b
    exact le (w857491.1.ge trivial)
  generalize hE : adjoin Ω (Φ k ψ ι : Set L) = E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Ω E).injective
  obtain ⟨S, hS⟩ := fL
  have hS' : adjoin E (S : Set L) = ⊤ := top_unique fun a _ =>
    (adjoin_le_iff (T := (adjoin E (S : Set L)).restrictScalars Ω)).2 (subset_adjoin E (S : Set L)) (hS.ge trivial)
  obtain ⟨w, ws, w821038⟩ := w580646 _ hS'
  have := (S.finite_toSet.subset ws).fintype
  obtain ⟨D', hD', -⟩ := (w676138 E L ⟨S, hS'⟩ w _ w821038).1
  refine w821038.isEmpty_iff_isAlgebraic.1 ⟨fun a => ?_⟩
  have z := key ((D' a).restrictScalars Ω) (fun b hb => (D' a).map_algebraMap ⟨b, hE.le (subset_adjoin Ω _ hb)⟩) a
  have o := hD'.dual a a
  rw [if_pos rfl] at o
  exact one_ne_zero (o.symm.trans z)
theorem w064912 (w939172 : w258468.W.w358022) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] {s s' : ℕ} {z : σ → K} (h : w258468.V.w117227 k s z) (l : s ≤ s') : w258468.V.w117227 k s' z :=
  let ⟨a, b, c, θ, d, e⟩ := h; ⟨a.trans l, b, c.trans l, θ, d, ((w939172 k K _ _ z ![θ] s s').2.1 e).1 l⟩
theorem w926698 (w676138 : w803620.w846000) (rel : w803620.w243048) (pow : w803620.w896348) (w566004 : w803620.w164138) (w420115 : w803620.w969590) (w190975 : w803620.w224932) (vec : w803620.w226204) (w761743 : w803620.w942037) (w939172 : w258468.W.w358022) (w301269 : w258468.V.w811198) (rev : w258468.V.w359334)
    (w467944 : w258468.V.w177101) : w258468.V.w793860 := by
  obtain ⟨w359147, d1, d2⟩ := w301269
  obtain ⟨w139439, v1, v2⟩ := rev
  obtain ⟨CP, p1, p2⟩ := w467944
  intro k _ _ s hb Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D w442252 tb w357546 ge gt sz
  obtain ⟨m, hm, m1, r, ψ, bi, hψ, hg⟩ := hb Ω R τ κ t y D w442252 tb w357546 ge gt
  have := w803620.w684624 k Ω
  have cd : card τ + card κ ≤ s := Fintype.card_sum.symm.trans_le sz.1
  have hr : r ≤ w359147 (s + m) := (v857391 (w761743 Ω R w357546.fg κ y D w357546 m).1 bi.2.1 hψ).trans
    (d2 _ Ω R w357546.fg κ y D w357546 (w064912 w939172 (p2 s k Ω R τ κ t y D w442252 tb w357546 ge gt sz).1 (Nat.le_add_right _ _)) m (Nat.le_add_left _ _)).1
  obtain ⟨i, hi, h⟩ := fin w676138 rel pow w566004 w420115 w190975 w442252 tb w357546.fg w357546.tb ge hm (range_comp_subset_range _ _) bi hg (N₀ := s + m + (s + card τ + 1) * m + r + 4) (Nat.le_add_left _ _)
    (fun N => w139439 (CP (N * N) + CP (N * N) * w359147 (CP (N * N) + N))) fun N hN A _ F e B _ _ _ _ j pj => by
      have := w803620.w684624 k F
      refine ⟨v905798 w676138 pow vec w190975 F Ω R w357546.fg ge r ψ bi gt N (by omega) B j pj, fun D' f' u w753228 hu => ?_⟩
      have : Nonempty (Fin N × Fin r) := ⟨⟨0, by omega⟩, ⟨0, bi.1⟩⟩
      have s1 := (p2 (N * N) k Ω R τ κ t y D w442252 tb w357546 ge gt (w064912 w939172 sz (le_trans (by omega) (Nat.le_mul_self N)))).2 (Fin N × Fin r)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.mul_le_mul_left _ (by omega)) A
      rw [← e] at s1
      replace s1 : w258468.V.w117227 F (CP (N * N)) (Z (fun i : ↥Aᶜ => t i) y j) := s1 B j pj
      generalize Z (fun i : ↥Aᶜ => t i) y j = z at s1 f' hu ⊢
      generalize CP (N * N) = P at s1 ⊢
      have s2 : ∀ i, w258468.W.w806956 F z (w359147 (P + N)) ![u i] := fun i => by
        obtain ⟨g, g', a, a', q⟩ := hu i
        have l : ∀ O : ValuationSubring B, ht z O ^ ((s + card τ + 1) * m) ≤ ht z O ^ (P + N) := fun O => pow_le_pow_right' (w017923 _ _) (by omega)
        exact q ▸ (d2 _ F B f'.fg _ z D' f' (w064912 w939172 s1 (Nat.le_add_right P N)) m (by omega)).2 g g' (fun O o => (a O o).mono (l O)) fun O o => (a' O o).mono (l O)
      obtain ⟨p, θ, χ, a1, a2, a3, ⟨φ, w560602, w531508⟩, w142267⟩ := v2 (P + P * w359147 (P + N)) F B _ z u (w064912 w939172 s1 (Nat.le_add_right _ _)) w753228
        (((w939172 F B _ _ z u _ _).2.1 ((w939172 F B _ _ z u _ 0).2.2.1 s2).1).1 ((Nat.mul_le_mul_right _ s1.1).trans (Nat.le_add_left _ _)))
      exact ⟨p, θ, φ, χ, fun q => a1 (w753228.1 (q.trans (map_zero _).symm)), a2, a3, w560602, fun O o => ⟨w531508 O o, w142267 O o⟩⟩
  exact ⟨_, Nat.mul_pos (lt_of_lt_of_le (by omega) (w180749 _ hm _ _ _)) bi.1, w375114 p1 d1 v1 cd hm m1 hr hi, h⟩
end w258468.w067974.V

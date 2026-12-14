import P.M40868

namespace w595962.v587365

open w242173.K Matrix w807688 w823596.w686899 IntermediateField

noncomputable def w159529 (g k m : ℕ) (C : List ℕ) (W : List (List w340002)) (ν : List w340002) (V : List (List w340002))
    (O : List w340002) (F : List (List w340002)) : w838412 g k m where
  classes := {a | (v813612 g k a : ℕ) ∈ C}
  table l := v377247 (v813612 _ _) (W.getD (v813612 _ _ l) [])
  w071700 := v377247 (v813612 g 8) ν
  value i := v377247 (v813612 _ _) (V.getD i [])
  origin i := O.getD i 0
  w382262 := F.map (v377247 finFunctionFinEquiv)

variable {α : Type} [Primcodable α] {g k m n r s d : α → ℕ}

theorem w691891 (hg : Computable g) (hk : Computable k) :
    Computable fun a => w100696 (g a) (16 * k a) :=
  (mul (add hg (const 1)) (pow (mul (add hg (const 1)) (pow (mul (const 16) hk) (const 2))) hg)).of_eq fun _ =>
    (w100696.eq_1 ..).symm

theorem w486935 (hg : Computable g) (hk : Computable k) : Computable fun a => w019135 (g a) (k a) :=
  (mul (mul (const 16) hk) (w691891 hg hk)).of_eq fun _ => (w019135.eq_1 ..).symm

theorem w274483 {x y c : α → ℕ} (hg : Computable g) (hr : Computable r) (hs : Computable s)
    (hx : Computable x) (hy : Computable y) (hc : Computable c) :
    ComputablePred fun a => lift (g a) (r a) (x a) = c a • lift (g a) (s a) (y a) :=
  (w275881 hg hr hs hx hy hc (const 0)).of_eq fun _ => by simp only [zero_smul, add_zero, exists_const]

theorem w644993 {x : α → ℕ} (hg : Computable g) (hr : Computable r) (hx : Computable x) :
    ComputablePred fun a => lift (g a) (r a) (x a) = 0 :=
  (w274483 hg hr hr hx hx (const 0)).of_eq fun _ => by rw [zero_smul]

variable [Primcodable w340002] [w064767] (D : w495676) {C : α → List ℕ} {W V F : α → List (List w340002)} {ν O : α → List w340002}
  (hg : Computable g) (hk : Computable k) (hm : Computable m) (hn : Computable n) (hr : Computable r)
  (hs : Computable s) (hd : Computable d) (hC : Computable C) (hW : Computable W) (hV : Computable V)
  (hF : Computable F) (hν : Computable ν) (hO : Computable O)

omit [w064767] in
include D hs hW hV in
theorem w387402 {ι : α → Type} (e : ∀ a, ι a ≃ Fin (s a)) : ComputablePred fun a =>
    Submodule.span w340002 (v377247 (e a) '' {u | u ∈ V a}) = Submodule.span w340002 (v377247 (e a) '' {u | u ∈ W a}) := by
  have k {V W : α → List (List w340002)} (hV : Computable V) (hW : Computable W) := w409585
    (r := fun a u => v377247 (e a) u ∈ Submodule.span w340002 (v377247 (e a) '' {u | u ∈ W a}))
    ((w536098 D.span (v908891 (hs.comp .fst) (v908891 .snd (hW.comp .fst)))).of_eq fun x => (w495690 (e x.1)).symm) hV
  exact (w912576 (k hV hW) (k hW hV)).of_eq fun a => by
    simp only [le_antisymm_iff, Submodule.span_le, Set.image_subset_iff]
    rfl

omit [w064767] in
include D hg hk hm hr hs hC hW hV in
theorem w666403 : ComputablePred fun a =>
    Submodule.span w340002 (Set.range fun i : Fin (m a) => v377247 (v813612 (g a) (s a)) ((V a).getD i [])) =
      Submodule.span w340002 ((fun b l => v377247 (v813612 (g a) (r a)) ((W a).getD (v813612 _ _ l) []) b) ''
        {b | ∀ z, (v813612 (g a) (k a) z : ℕ) ∈ C a →
          (k a : ℤ) ∣ (w561525.up b).1 ⬝ᵥ (w561525.up z).2 - (w561525.up b).2 ⬝ᵥ (w561525.up z).1}) := by
  classical
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := v206528 .fst
  have p := w208093 (w377136 (w132371 .snd (hC.comp π)) (w747957 (natCast (hk.comp π))
    (w935832 (hg.comp π) (hr.comp π) (hk.comp π) (snd .fst) .snd))) ((w103860 hg hk).comp .fst)
  have c := map ((w103860 hg hs).comp .fst) (h := fun (x : α × ℕ) l => ((W x.1).getD l []).getD x.2 0)
    (by fun_prop)
  refine (w387402 D (mul (pow hs hg) (pow hs hg)) (w727730 (w174352 (w103860 hg hr) p) c)
    (w727730 (v377363 hm) (v456483 (hV.comp .fst) .snd (const [])))
      fun a => v813612 (g a) (s a)).of_eq fun a => Eq.congr (congrArg _ ?_) (congrArg _ ?_)
  · simp [Set.ext_iff, Fin.exists_iff]
  · ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, List.mem_filter, exists_exists_and_eq_and, and_assoc,
      decide_eq_true_eq, ← w133583 (v813612 _ _), ← w303307 (v813612 _ _), ← w147086,
      funext_iff, v377247, w523551]

include D hg hm hs hd hV hF in
theorem w414531 : ComputablePred fun a => ∀ v : (Fin (d a) → Fin (m a)) → w340002,
    (∀ l, ∑ μ, v μ * ∏ j, v377247 (v813612 (g a) (s a)) ((V a).getD (μ j) []) l = 0) ↔
      v ∈ Submodule.span w340002 {Q | Q ∈ (F a).map (v377247 finFunctionFinEquiv)} := by
  have c : Computable fun x : (α × ℕ) × ℕ =>
    ((List.range (d x.1.1)).map fun j => ((V x.1.1).getD (v219170 (m x.1.1) x.2 j) []).getD x.1.2 0).prod := by fun_prop
  have L := w727730 (w103860 hg hs) (w727730 (v377363 ((pow hm hd).comp .fst)) c)
  refine (w536098 D.kernel (v908891 (pow hm hd) (v908891 L hF))).of_eq fun a => (w432838 finFunctionFinEquiv).symm.trans
    (forall_congr' fun v => iff_congr ?_ (by simp only [List.mem_map]; rfl))
  have p : ∀ f : ℕ → w340002, ((List.range (d a)).map f).prod = ∏ j : Fin (d a), f j := fun f => Finset.prod_range f
  simp only [List.forall_mem_map, ← w303307 (v813612 _ _), dotProduct, v377247, w523551, p,
    w052294]

omit [w064767] in
include hg hk hm hr hs hW hV hν hO in
theorem w387441 : ComputablePred fun a => ∀ l, w561525.up l = 0 →
    (∀ i : Fin (m a), v377247 (v813612 (g a) (s a)) ((V a).getD i []) l = (O a).getD i 0) ∧
      ∀ b b', w561525.up b' = k a • w561525.up b → v377247 (v813612 (g a) (r a)) ((W a).getD (v813612 _ _ l) []) b' =
        v377247 (v813612 (g a) 8) (ν a) b := by
  have π : Computable fun x : ((α × ℕ) × ℕ) × ℕ => x.1.1.1 := v206528 (v206528 .fst)
  have p := w377136 (w274483 (hg.comp π) (hr.comp π) (const 8) .snd (snd .fst) (hk.comp π))
    (w432057 (v456483 (v456483 (hW.comp π) (snd (v206528 .fst)) (const [])) .snd (const 0)) (v456483 (hν.comp π) (snd .fst) (const 0)))
  have q := w409585 (r := fun (x : α × ℕ) i => ((V x.1).getD i []).getD x.2 0 = (O x.1).getD i 0)
    (w432057 (by fun_prop) (by fun_prop)) (v377363 (hm.comp .fst))
  refine (w208093 (w377136 (w644993 (hg.comp .fst) (hs.comp .fst) .snd) (w912576 q
    (w208093 (w208093 p ((w103860 hg hr).comp (v206528 .fst)))
      ((w103860 hg (const 8)).comp .fst)))) (w103860 hg hs)).of_eq fun a => ?_
  simp only [← w303307 (v813612 _ _), ← w303307 (Equiv.refl (Fin (m a))), ← w147086,
    v377247, Equiv.refl_apply]

omit [w064767] in
include D hg hn hν in
theorem w095583 : ComputablePred fun a => w667936 (n a) (v377247 (v813612 (g a) 8) (ν a)) := by
  classical
  have c := w103860 hg (const 8)
  have p := w275881 (hg.comp (v206528 (Computable.fst (α := α × ℕ)))) (const 8) (const 8) .snd (snd .fst)
    (const 1) (const 2)
  have L := w727730 (w174352 (c.comp .fst) p) (v456483 (hν.comp (v206528 .fst)) .snd (const 0))
  have q := w536098 D.w075092
    (v908891 (hn.comp (v206528 .fst)) (v908891 (v456483 (hν.comp (v206528 .fst)) .snd (const 0)) (L.comp .fst)))
  refine (w208093 (w208093 q (c.comp .fst)) c).of_eq fun a => ?_
  simp only [← w303307 (v813612 _ _), ← w133583 (v813612 _ _), ← w147086, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

include D hg hk hm hn hr hs hC hV in
theorem w849640 : ComputablePred fun a => ∀ l z, (v813612 (g a) (k a) z : ℕ) ∈ C a →
    ∀ t : (Fin (g a) → ℤ) × (Fin (g a) → ℤ), w561525.up l = r a • (w561525.up z + k a • t) →
      ∀ i j : Fin (m a), w992508 (n a)
      (v377247 (v813612 (g a) (s a)) ((V a).getD i []) l / v377247 (v813612 (g a) (s a)) ((V a).getD j []) l) := by
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := v206528 .fst
  have u := w536098 D.w595605 (g := fun x : ((α × ℕ) × ℕ) × ℕ => (n x.1.1.1,
    ((V x.1.1.1).getD x.1.2 []).getD x.1.1.2 0 / ((V x.1.1.1).getD x.2 []).getD x.1.1.2 0)) (by fun_prop)
  have q := w208093 (w208093 u (v377363 (hm.comp π))) (v377363 (hm.comp .fst))
  refine (w208093 (w208093 (w377136 (w132371 .snd (hC.comp π)) (w377136
    (w275881 (hg.comp π) (hs.comp π) (hk.comp π) (snd .fst) .snd (hr.comp π) (hk.comp π))
      (w536098 q .fst))) ((w103860 hg hk).comp .fst)) (w103860 hg hs)).of_eq fun a => ?_
  simp only [← w303307 (v813612 _ _), ← w303307 (Equiv.refl (Fin (m a))), ← w147086,
    v377247, Equiv.refl_apply, forall_exists_index]

include D hg hk hm hn hC hW hV hF hν hO in
theorem w288351 {β : α → w340002} (hβ : Computable β) : ComputablePred fun a =>
    (w159529 (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).v225906 ℚ⟮β a⟯ (n a) := by
  have N := mul (const 16) hk
  have T := mul N (w486935 hg hk)
  have μ {l : α × ℕ → w340002} (hl : Computable l) := w536098 D.w688782 (v908891 (hβ.comp .fst) hl)
  have z := w288997 (r := fun a z => z ∈ C a ∧ lift (g a) (k a) z = 0) (w912576 (w132371 .snd (hC.comp .fst))
    (w644993 (hg.comp .fst) (hk.comp .fst) .snd)) (w103860 hg hk)
  have o := w208093 (μ (v456483 (hO.comp .fst) .snd (const 0))) (v377363 hm)
  have f := w208093 (w208093 (w536098 D.w688782 (v908891 (hβ.comp (v206528 .fst))
    (v456483 (snd .fst) .snd (const 0)))) (v377363 ((pow hm (w691891 hg hk)).comp .fst))) hF
  refine (w912576 (w912576 z (w536098 D.table (v908891 (v908891 hg (v908891 N (w486935 hg hk))) hW))) (w912576 (w912576
    (w666403 D hg hk hm N T hC hW hV) (w414531 D hg hm T (w691891 hg hk) hV hF))
      (w912576 (w912576 o f) (w912576 (w387441 hg (mul (const 2) hk) hm N T hW hV hν hO) (w912576
        (w095583 D hg hn hν) (w849640 D hg hk hm hn
          (mul (const 4) (w486935 hg hk)) T hC hV)))))).of_eq fun a => ?_
  simp only [← w133583 (v813612 _ _), ← w303307 finFunctionFinEquiv,
    ← w303307 (Equiv.refl (Fin (m a))), ← w147086]
  exact ⟨fun ⟨⟨p₁, p₂, _, _, p₃⟩, ⟨p₄, p₅⟩, ⟨p₆, w004538⟩, w385682, p⟩ => ⟨fun e => p₂ (by simp [w019135, e]), p₁, p₃, p₄, p₅,
    ⟨p₆, List.forall_mem_map.2 w004538⟩, w385682, p.1, p.2⟩, fun h => ⟨⟨h.zero_mem,
      by simp [w019135, w100696, h.ne_zero], by omega, dvd_mul_right _ _, h.w551539⟩,
        ⟨h.w223354, h.kernel⟩, ⟨h.w129731.1, List.forall_mem_map.1 h.w129731.2⟩,
        h.zero, h.w442916, h.w595605⟩⟩

end w595962.v587365

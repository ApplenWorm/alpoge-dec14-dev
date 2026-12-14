import P.M79535

namespace w595962.v587365

open w242173.K w807688 w823596.w686899 w823596.w454763 IntermediateField

abbrev v107705 : Type := (ℕ × ℕ) × (List ℕ × List (List w340002) × List w340002) × List (List w340002) × List w340002 × List (List w340002)

noncomputable def v338238 (g : ℕ) (x : v107705) : w838412 g x.1.1 x.1.2 :=
  w159529 g x.1.1 x.1.2 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def w634149 (g k m j T d : ℕ) (S : List w340002) : List v107705 := [(k, m)] ×ˢ ((List.range (k ^ g * k ^ g)).sublists' ×ˢ
  w592268 (w592268 S ((16 * k) ^ g * (16 * k) ^ g)) T ×ˢ w592268 S (8 ^ g * 8 ^ g)) ×ˢ
    w592268 (w592268 S T) m ×ˢ w592268 S m ×ˢ w592268 (w592268 S (m ^ d)) j

noncomputable def w982453 (d m : ℕ) (Q : List w340002) : List (w340002 × List ℕ) :=
  (List.range (m ^ d)).map fun c => (Q.getD c 0, (List.range d).map (v219170 m c))

theorem w634773 {g n : ℕ} {x : v107705} {K : w870640} (l : x.2.2.2.1.length = x.1.2) (v : (v338238 g x).v225906 K n)
    (A : w589644 K) (h : (v338238 g x).w012522 A) :
    w807485 (x.2.2.2.1, x.2.2.2.2.map (w982453 (w100696 g (16 * x.1.1)) x.1.2)) A := by
  obtain ⟨⟨k, m⟩, c, V, O, F⟩ := x
  obtain rfl : O.length = m := l
  have o : O.get = fun i => O.getD i.1 0 := funext fun i => by simp
  obtain ⟨ch, p, q⟩ := h
  refine ⟨List.forall_mem_iff_get.2 (o ▸ v.w129731.1), List.forall_mem_map.2 fun Q m => List.forall_mem_map.2
    ((w303307 finFunctionFinEquiv).1 (List.forall_mem_map.1 v.w129731.2 Q m)), ch, o ▸ p, fun y =>
      (q y).trans (and_congr_right' (List.forall_mem_map.trans (Iff.symm (List.forall_mem_map.trans
        (forall₂_congr fun Q _ => Eq.congr_left (.symm ?_))))))⟩
  have s : ∀ t (f : ℕ → w340002), ((List.range t).map f).sum = ∑ i : Fin t, f i := fun _ => Finset.sum_range
  have s' : ∀ t (f : ℕ → w340002), ((List.range t).map f).prod = ∏ i : Fin t, f i := fun _ => Finset.prod_range
  simp only [w982453, List.map_map, s, s', Function.comp_apply]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ fun μ => by
    simp only [w052294]
    simp [v377247]

theorem v281767 {g k m n : ℕ} {K : w870640} {c : w838412 g k m} (v : c.v225906 K n) {S : List w340002}
    (h : ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨ (∃ Q ∈ c.w382262, ∃ μ, Q μ = z) → z ∈ S) :
    ∃ y, ((k, m), y) ∈ w634149 g k m c.w382262.length ((16 * k * w019135 g k) ^ g * (16 * k * w019135 g k) ^ g)
      (w100696 g (16 * k)) S ∧ v338238 g ((k, m), y) = c := by
  classical
  have r {ι : Type} {t : ℕ} (e : ι ≃ Fin t) {w : ι → w340002} (o : ∀ b, w b ∈ S) : ∃ u ∈ w592268 S t, v377247 e u = w :=
    w739677 e (ρ := id) 0 fun b => ⟨_, o b, rfl⟩
  have : NeZero (16 * k * w019135 g k) := ⟨by simp [w019135, w100696, v.ne_zero]⟩
  obtain ⟨z₁, z₂⟩ := v.zero 0 rfl
  have b {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, Nat.pos_of_ne_zero v.ne_zero]
  obtain ⟨W, w₁, w₂⟩ := w739677 (v813612 _ _) [] fun l => r (v813612 _ _) fun b => h _ (.inl ⟨l, b, rfl⟩)
  obtain ⟨ν, n₁, n₂⟩ := r (v813612 g 8) fun a => h _ (.inl ⟨_, _, z₂ a (fun i => ⟨_, b (i := a.1 i)⟩,
    fun i => ⟨_, b (i := a.2 i)⟩) (by simp [w561525.up, funext_iff])⟩)
  obtain ⟨V, v₁, v₂⟩ := w739677 (.refl _) [] fun i => r (v813612 _ _) fun l => h _ (.inr (.inl ⟨i, l, rfl⟩))
  obtain ⟨O, o₁, o₂⟩ := r (.refl _) fun i => h _ (.inr (.inl ⟨i, _, z₁ i⟩))
  choose! f f₁ f₂ using fun Q (o : Q ∈ c.w382262) => r finFunctionFinEquiv fun μ => h _ (.inr (.inr ⟨Q, o, μ, rfl⟩))
  refine ⟨(((List.range (k ^ g * k ^ g)).filter fun x => ∃ a ∈ c.classes, (v813612 g k a : ℕ) = x, W, ν), V, O,
    c.w382262.map f), ?_, ?_⟩
  · simp only [w634149, List.mem_product, List.mem_singleton, List.mem_sublists', List.filter_sublist, w₁, n₁, v₁, o₁,
      true_and]
    exact w922530.2 ⟨List.length_map _, List.forall_mem_map.2 f₁⟩
  · cases c
    rw [v338238, w159529, w838412.mk.injEq]
    exact ⟨by simp [Fin.val_inj, -Prod.exists], w₂, n₂, v₂, o₂,
      List.map_map.trans ((List.map_congr_left f₂).trans (List.map_id' _))⟩

variable {α : Type} [Primcodable α]

theorem w758048 {β γ : Type} [Primcodable β] [Primcodable γ] {l : α → List β} {l' : α → List γ}
    (h : Computable l) (h' : Computable l') : Computable fun a => l a ×ˢ l' a :=
  v622743 h (h := fun a b => (l' a).map (Prod.mk b)) (by fun_prop)

variable [Primcodable w340002] {g k m j T d : α → ℕ}

theorem w032762 {S : α → List w340002} (hg : Computable g) (hk : Computable k) (hm : Computable m)
    (hj : Computable j) (hT : Computable T) (hd : Computable d) (hS : Computable S) :
    Computable fun a => w634149 (g a) (k a) (m a) (j a) (T a) (d a) (S a) :=
  have N := pow (mul (const 16) hk) hg
  (w758048 (v189870 (const []) (v908891 hk hm)) (w758048 (w758048
    (w995772 (w103860 hg hk)) (w758048 (w690963 (w690963 hS (mul N N)) hT)
      (w690963 hS (mul (pow (const 8) hg) (pow (const 8) hg))))) (w758048
        (w690963 (w690963 hS hT) hm) (w758048 (w690963 hS hm)
          (w690963 (w690963 hS (pow hm hd)) hj))))).of_eq fun _ => (w634149.eq_1 ..).symm

theorem w994840 {F : α → List (List w340002)} (hd : Computable d) (hm : Computable m) (hF : Computable F) :
    Computable fun a => (F a).map (w982453 (d a) (m a)) := by
  have := pow hm hd
  unfold w982453
  refine map hF (map (v377363 (this.comp .fst)) ?_)
  fun_prop

end v587365

open v587365 w807688 w823596.w686899 IntermediateField

theorem w029192 (h : ∀ [Primcodable w340002], w196296 → w495676) : w979083 := by
  intro _ c
  classical
  have : w064767 := ⟨c.1, c.2⟩
  obtain ⟨S, hS, s⟩ := w823596.w046291.w402655
  have π : Computable fun x : ((w340002 × ℕ) × ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.2.1 := v206528 (snd .fst)
  have T := pow (mul (mul (const 16) (v206528 .snd)) (w486935 π (v206528 .snd))) π
  have H := v377363 (add (snd (Computable.snd (α := w340002 × ℕ) (β := ℕ × ℕ))) (const 1))
  have L := w474244 (w758048 H (w758048 H H)) (w032762 π
    (v206528 .snd) (v206528 (snd .snd)) (snd (snd .snd)) (mul T T) (w691891 π (v206528 .snd)) (hS.comp (snd (snd .fst))))
  have x : Computable fun x : ((w340002 × ℕ) × ℕ × ℕ) × v107705 => x.2.2 := snd .snd
  have v : ComputablePred fun x : ((w340002 × ℕ) × ℕ × ℕ) × v107705 => (v338238 x.1.2.1 x.2).v225906 ℚ⟮x.1.1.1⟯ x.1.1.2 :=
    w288351 (h c) (v206528 (snd .fst)) (v206528 (v206528 .snd)) (snd (v206528 .snd)) (snd (v206528 .fst)) (v206528 (v206528 x))
      (v206528 (snd (v206528 x))) (v206528 (snd x)) (snd (snd (snd x))) (snd (snd (v206528 x))) (v206528 (snd (snd x))) (v206528 (v206528 .fst))
  refine ⟨_, w727730 (w174352 L (w912576 v (w432057 (v563674 (v206528 (snd (snd x)))) (snd (v206528 .snd)))))
    (v908891 (v206528 (snd (snd x))) (w994840 (w691891 (v206528 (snd .fst))
      (v206528 (v206528 .snd))) (snd (v206528 .snd)) (snd (snd (snd x))))), fun α n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c v o => ?_⟩
  · rintro _ ⟨y, ⟨-, v, l⟩, rfl⟩
    exact ⟨_, _, _, v, w634773 l v⟩
  · obtain ⟨y, p, rfl⟩ := v281767 v fun z q => (s H z).2 (o.2 z q)
    have l := (w823596.w454763.w922530.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩, v, l⟩,
      w634773 l v⟩

end w595962

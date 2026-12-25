/--
Show that alternating sums of sublists over all sublists
only depend on L[0] for a list L
-/

-- Constructing all sublists
def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => subs xs ++ (subs xs).map (x :: ·)
#eval subs [2]

theorem subs_singleton (a : α) : subs [a] = [[], [a]] := by
  simp[subs]

-- Alternating sums over lists
def altSum : List Int → Int
  | [] => 0
  | x :: xs => x - altSum xs

#eval altSum [1,2,3,4,5,6]

--theorem altSum_singleton (a : α) : altSum a = a := by

theorem altSum_cancel (s : List Int) (x : Int) : altSum s + altSum (x :: s) = x := by
  simp[altSum]
  omega


-- Lemma from mathlib
theorem add_add_add_comm (a b c d : Int) : a + b + (c + d) = a + c + (b + d) := by
  simp only [Int.add_left_comm, Int.add_assoc]


theorem sum_helper(x : Int)(l : List (List Int)): (List.map altSum l).sum + (List.map (altSum ∘ fun x1 => x :: x1) l).sum = x * l.length := by
  induction l with
  | nil => simp
  | cons y ys tail_ih =>
    --simp only [List.map_cons, List.sum_cons]
    simp[altSum]
    rw[add_add_add_comm]
    rw[tail_ih]
    have h : altSum y + (x - altSum y) = x :=by omega
    rw[h]
    rw[Int.mul_add, Int.mul_one]
    omega


-- len(subsets) = 2^|xs|
theorem subs_length {α : Type} (xs : List α) :
    (subs xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [subs]
    rw [List.length_append, List.length_map]
    rw [ih]
    rw [List.length_cons]
    rw [Nat.pow_succ, Nat.mul_two]


-- Challenges

#eval (subs (1 :: [2,3]))
#eval (subs (1 :: [2,3])).map altSum


-- The sum of alternating sums of x ∷ xs only depends on x
theorem altSum_subs (x : Int) (xs : List Int) :
    ((subs (x :: xs)).map altSum).sum = x * 2 ^ xs.length := by
    simp only [subs, List.map_append, List.sum_append, List.map_map]
    simp[sum_helper, subs_length]

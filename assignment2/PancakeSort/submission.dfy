// Please, before you do anything else, add your names here:
// Group:    <Group number>
// Member 1: Gijs Laurens Marie Buist: 2130459
// Member 2: <Full name 2>: <Student number 2>

include "assignment.dfy"
 
module Submission refines Assignment {
  // reverses the first k+1 elements of a
  method Flip(a: array<int>, k: int)
    requires 0 <= k < a.Length
    modifies a
    ensures forall i :: 0 <= i <= k ==> a[i] == old(a[k - i])
    ensures forall i :: k < i < a.Length ==> a[i] == old(a[i])
    ensures multiset(a[..]) == multiset(old(a[..]))
  {
    var i, j := 0, k;
    while i < j
      invariant 0 <= i && j < a.Length && i + j == k
      invariant forall t :: 0 <= t < i ==> a[t] == old(a[k - t]) && a[k-t] == old(a[t])
      invariant forall t :: i <= t <= j ==> a[t] == old(a[t])
      invariant forall t :: k < t < a.Length ==> a[t] == old(a[t])
      invariant multiset(a[..]) == multiset(old(a[..]))
      decreases j - i
    {
      ghost var s := a[..];
      a[i], a[j] := a[j], a[i];
      assert a[..] == s[i := s[j]][j := s[i]];
      assert multiset(a[..]) == multiset(s);
      i, j := i + 1, j - 1;
    }
  }

  // Index of a maximum of a[0..size).
  method IndexOfMax(a: array<int>, size: int) returns (m: int)
    requires 0  < size <= a.Length
    ensures 0 <= m < size
    ensures forall i :: 0 <= i < size ==> a[i] <= a[m]
  {
    m := 0;
    var i := 1;
    while i < size
      invariant 1 <= i <= size
      invariant 0 <= m < i
      invariant forall t :: 0 <= t < i ==> a[t] <= a[m]
      decreases size - i
    {
      if a[i] > a[m] { m := i; }
      i := i + 1;
    }
  }
  
  @TimeLimit(60)
  method PancakeSort(a: array<int>)
    // postconditions copied from module Assignment
    ensures sorted(a, 0, a.Length)
    ensures multiset(a[..]) == multiset(old(a[..]))
  {
    var size := a.Length;
    while size > 1 
      invariant 0 <= size <= a.Length
      invariant sorted(a, size, a.Length)
      invariant forall p, q :: 0 <= p < size <= q < a.Length ==> a[p] <= a[q]
      invariant multiset(a[..]) == multiset(old(a[..]))
      decreases size
    {
      var m := IndexOfMax(a, size); 
      Flip(a, m);
      assert forall i :: 0 <= i < size ==> a[i] <= a[0];
      ghost var front := a[0];                       
      Flip(a, size - 1);
      assert a[size - 1] == front;
      assert forall p :: 0 <= p < size - 1 ==> a[p] <= a[size - 1];              
      size := size - 1;
    }
  } 
}
